#include "collect.h"

namespace yugo::detail {
NodeId Collector::iteration_source(NodeId id) {
    const auto syntax = node(id);
    const bool explicit_mode = syntax.kind == NodeKind::Unary &&
                               (syntax.op == TokenKind::Borrow || syntax.op == TokenKind::Inout ||
                                syntax.op == TokenKind::Consume);
    const auto mode = explicit_mode ? syntax.op : TokenKind{};
    const auto operand = explicit_mode ? syntax.operand() : id;
    const bool writable = mode == TokenKind::Inout;
    const bool consuming = mode == TokenKind::Consume;
    const bool sliced = node(operand).kind == NodeKind::Index && slice_index(operand);
    auto type = expression(sliced && writable ? id : operand);
    if (!type) {
        return {};
    }
    auto unary = [&](TokenKind operation, NodeId value) {
        Node result{NodeKind::Unary, node(value).span};
        result.op = operation;
        result.set_operand(value);
        return iteration_node(std::move(result));
    };
    auto call = [&](std::string_view helper, NodeId value) {
        return iteration_call(helper, {value}, id);
    };
    auto conforms = [&](const char* name) {
        auto found = protocol_names_.find(name);
        return found != protocol_names_.end() && sem_.types.conforms(type, found->second);
    };
    auto source = operand;
    const auto kind = sem_.types[type].kind;
    const bool array = kind == sem::TypeKind::Array;
    const bool span = kind == sem::TypeKind::Span;
    if (writable && !info(operand).place && !sliced && !span) {
        error(id, "E0216", "mutable iteration requires named mutable storage");
        return {};
    }
    if (span && consuming) {
        error(id, "E0258", "a span supports copied, borrowed or mutable iteration only");
        return {};
    }
    if (array && consuming) {
        return call("core.array_into_iter", info(operand).place ? id : operand);
    }
    if (array) {
        source = call(writable ? "core.write_span" : "core.read_span",
                      writable ? unary(TokenKind::Amp, operand) : operand);
    } else if (span) {
        const bool write_span = sem_.types.span(type).writable;
        if (writable && !write_span) {
            error(id, "E0206", "mutable iteration requires a WriteSpan");
            return {};
        }
        if (sliced && writable) {
            source = id;
        } else if (info(operand).place) {
            source = unary(writable ? TokenKind::Inout : TokenKind::Borrow, operand);
            sem_.iteration_reborrows.insert(source.value);
        } else if (!writable && write_span) {
            source = call("core.read_only", operand);
        }
    } else {
        if ((!explicit_mode || consuming) && conforms("core.Iterator")) {
            if (!consuming && info(operand).place && !sem_.types.copyable(type)) {
                error(id, "E0258", "a named noncopyable iterator requires 'consume'");
                return {};
            }
            return consuming && info(operand).place ? id : operand;
        }
        if (consuming || (!explicit_mode && !conforms("core.Iterable") &&
                          sem_.types.copyable(type) && conforms("core.ConsumingIterable"))) {
            if (!conforms("core.ConsumingIterable")) {
                error(id, "E0258",
                      "consuming iteration requires 'core.ConsumingIterable' or "
                      "'core.Iterator'");
                return {};
            }
            return call("core.into_iter", consuming && info(operand).place ? id : operand);
        }
        const auto contract = writable ? "core.MutableIterable" : "core.Iterable";
        if (!conforms(contract)) {
            error(id, "E0258",
                  "this iteration mode requires conformance to '" + std::string(contract) + "'");
            return {};
        }
        if (info(operand).place && span_iteration(type, writable)) {
            Node method{NodeKind::Member, node(operand).span};
            method.name = c_.atoms.intern(writable ? "mutable_span" : "span");
            method.set_base(operand);
            Node view{NodeKind::Call, node(operand).span};
            view.set_callee(iteration_node(std::move(method)));
            source = iteration_node(std::move(view));
        } else {
            return call(writable                    ? "core.mutable_iterator"
                        : mode == TokenKind::Borrow ? "core.borrow_iterator"
                                                    : "core.copy_iterator",
                        writable ? unary(TokenKind::Amp, operand) : operand);
        }
    }
    return source ? call(writable                    ? "core.mutable_span_iterator"
                         : mode == TokenKind::Borrow ? "core.borrow_span_iterator"
                                                     : "core.copy_span_iterator",
                         source)
                  : NodeId{};
}

namespace {
std::string_view adapter_factory(std::string_view spelling) {
    return spelling == "map"          ? "core.map_iterator"
           : spelling == "filter"     ? "core.filter_iterator"
           : spelling == "take"       ? "core.take_iterator"
           : spelling == "skip"       ? "core.skip_iterator"
           : spelling == "take_while" ? "core.take_while_iterator"
                                      : std::string_view{};
}
}

bool Collector::iteration_method(std::string_view spelling) {
    return spelling == "iterator" || spelling == "enumerate" || spelling == "zip" ||
           lazy_adapter_method(spelling);
}

bool Collector::lazy_adapter_method(std::string_view spelling) {
    return !adapter_factory(spelling).empty();
}

bool Collector::iteration_source_type(sem::TypeId type) {
    if (!type) {
        return false;
    }
    const auto kind = sem_.types[type].kind;
    if (kind == sem::TypeKind::Array || kind == sem::TypeKind::Span) {
        return true;
    }
    for (auto contract : {"core.Iterable", "core.Iterator", "core.ConsumingIterable"}) {
        auto found = protocol_names_.find(contract);
        if (found != protocol_names_.end() && sem_.types.conforms(type, found->second)) {
            return true;
        }
    }
    return false;
}

bool Collector::owns_method(sem::TypeId type, Atom method) {
    auto definition = sem_.types[type].definition ? sem_.types[type].definition : type;
    if (methods_.contains(type_name(definition) + "." + name(method))) {
        return true;
    }
    const auto protocols = sem_.types[type].kind == sem::TypeKind::Dynamic
                               ? std::vector<sem::ProtocolId>{sem_.types.dynamic(type).protocol}
                               : sem_.types.protocols_of(type);
    for (auto protocol : protocols) {
        for (auto requirement : sem_.protocols[protocol.value].inherited_requirements) {
            if (sem_.functions[requirement.value].name == method) {
                return true;
            }
        }
    }
    return false;
}

sem::TypeId Collector::iteration_adapter(NodeId id) {
    if (auto found = sem_.iteration_values.find(id.value); found != sem_.iteration_values.end()) {
        return info(found->second).type;
    }
    const auto syntax = node(id);
    const auto member = node(syntax.callee());
    const auto spelling = name(member.name);
    const auto factory = adapter_factory(spelling);
    const bool unary = spelling == "zip" || !factory.empty();
    auto arguments = c_.ast.children(id);
    if (arguments.size() != (unary ? 1u : 0u) ||
        (!arguments.empty() && node(arguments.front()).name)) {
        error(id, "E0207",
              "'" + spelling + "' takes " + (unary ? "one unlabeled argument" : "no arguments"));
        return {};
    }
    auto source = iteration_source(member.base());
    if (!source) {
        return {};
    }
    // Check left before normalizing right; lowering preserves this evaluation order.
    if (!expression(source)) {
        return {};
    }
    NodeId expanded = source;
    if (!factory.empty()) {
        expanded = iteration_call(factory, {source, node(arguments.front()).operand()}, id);
    } else if (spelling == "enumerate") {
        expanded = iteration_call("core.enumerate", {source}, id);
    } else if (spelling == "zip") {
        auto right = iteration_source(node(arguments.front()).operand());
        if (!right) {
            return {};
        }
        expanded = iteration_call("core.zip", {source, right}, id);
    }
    if (!expanded) {
        return {};
    }
    sem_.iteration_values[id.value] = expanded;
    auto type = expression(expanded);
    info(id) = info(expanded);
    info(id).place = false;
    return type;
}
}
