#include "collect.h"
#include <algorithm>
#include <stdexcept>
#include <unordered_set>

namespace yugo::sem {
namespace {
Substitution result_environment(const OpaqueResult& result,
                                const std::vector<Argument>& arguments) {
    Substitution environment;
    for (size_t i = 0; i < result.formals.size(); ++i) {
        environment.emplace(result.formals[i].value, arguments.at(i));
    }
    return environment;
}

// Walk a type expression without opening any opaque leaf. Layout ignores phantom
// generic arguments and stops at indirection. Definitions depend on both.
template <class Visitor> bool walk_result(Types& types, TypeId root, bool layout, Visitor visit) {
    std::unordered_set<uint32_t> seen;
    size_t work = 0;
    auto walk = [&](auto&& self, TypeId type, unsigned depth, SourceSpan span) -> bool {
        if (++work > 65536 || depth > 256) {
            throw std::length_error("opaque result type work/depth limit (65536/256)");
        }
        if (!type || !seen.insert(type.value).second) {
            return false;
        }
        if (visit(type, span)) {
            return true;
        }
        auto child = [&](TypeId id, SourceSpan field = {}) {
            return self(self, id, depth + 1, field.file ? field : span);
        };
        const auto& data = types[type];
        if (!layout) {
            for (auto argument : data.arguments) {
                if (child(argument.type)) {
                    return true;
                }
            }
        }
        switch (data.kind) {
        case TypeKind::Record:
        case TypeKind::Tuple:
            for (const auto& field : types.record(type).fields) {
                if (child(field.type, field.span)) {
                    return true;
                }
            }
            break;
        case TypeKind::Enum:
            for (const auto& variant : types.enumeration(type).variants) {
                if (child(variant.payload, variant.span)) {
                    return true;
                }
            }
            break;
        case TypeKind::Array:
            return child(types.array(type).element);
        case TypeKind::Cell:
            return child(types.cell(type).element);
        case TypeKind::ManualStorage:
            return child(types.manual_storage(type).element);
        case TypeKind::Pointer:
        case TypeKind::Reference:
            return !layout && child(types.pointer(type).element);
        case TypeKind::Span:
            return !layout && child(types.span(type).element);
        case TypeKind::Guard:
            return !layout && child(types.guard(type).element);
        case TypeKind::Owner:
            return !layout && child(types.owner(type).element);
        case TypeKind::Parameter:
            return !layout &&
                   child(types.parameter(std::get<ParameterId>(data.data)).projection_base);
        case TypeKind::Function:
            if (!layout) {
                const auto& signature = types.function(type);
                for (auto input : signature.parameters) {
                    if (child(input)) {
                        return true;
                    }
                }
                return child(signature.result);
            }
            break;
        case TypeKind::Dynamic:
            if (!layout) {
                for (auto [_, binding] : types.dynamic(type).bindings) {
                    if (child(binding)) {
                        return true;
                    }
                }
                return child(types.dynamic(type).callable_signature);
            }
            break;
        default:
            break;
        }
        return false;
    };
    return walk(walk, root, 0, {});
}
} // namespace

bool Types::contains_opaque(TypeId type, bool inline_only) {
    return results_.size() > 1 && walk_result(*this, type, inline_only, [&](TypeId id, SourceSpan) {
               return bool(opaque_id(id));
           });
}

TypeId Types::declare_opaque(OpaqueResult result) {
    OpaqueResultId id{static_cast<uint32_t>(results_.size())};
    std::vector<Argument> arguments;
    for (auto formal : result.formals) {
        auto type = parameter(formal).type;
        arguments.push_back(type ? Argument{type, {}} : Argument{{}, {0, formal}});
    }
    result.bounds.opaque = id;
    results_.push_back(std::move(result));
    auto type = apply_opaque(id, std::move(arguments), 0);
    opaque(id).bounds.type = type;
    return type;
}

TypeId Types::apply_opaque(OpaqueResultId id, std::vector<Argument> arguments, unsigned depth) {
    auto key = "opaque:" + std::to_string(id.value);
    for (auto argument : arguments) {
        key += ":" + argument_key(argument);
    }
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    const auto& result = opaque(id);
    auto environment = result_environment(result, arguments);
    auto bounds = result.bounds;
    std::string description = "some ";
    if (bounds.callable) {
        bounds.callable = substitute(bounds.callable, environment, depth + 1);
        const auto& contract = dynamic(bounds.callable);
        description +=
            contract.protocol_name + "<" + (*this)[contract.callable_signature].name + ">";
    } else {
        description += bounds.display_name;
    }
    std::unordered_map<uint32_t, AssociatedBinding> bindings;
    auto limit = [&] {
        if (description.size() > 4096) {
            throw std::length_error("opaque type description limit (4096 bytes)");
        }
    };
    for (const auto& binding : result.bindings) {
        auto actual = substitute(binding.type, environment, depth + 1);
        description +=
            (bindings.empty() ? "<" : ", ") + binding.name + " = " + (*this)[actual].name;
        bindings.emplace(binding.member.value, AssociatedBinding{binding.syntax, actual});
        limit();
    }
    if (!bindings.empty()) {
        description += ">";
    }
    if (bounds.copyable) {
        description += " & Copyable";
    }
    if (bounds.send) {
        description += " & Send";
    }
    if (bounds.sync) {
        description += " & Sync";
    }
    description += " (" + result.producer;
    for (size_t i = 0; i < arguments.size(); ++i) {
        description += i ? ", " : "<";
        auto argument = arguments[i];
        description += argument.type             ? (*this)[argument.type].name
                       : argument.size.parameter ? parameter(argument.size.parameter).display_name
                                                 : std::to_string(argument.size.value);
        limit();
    }
    description += arguments.empty() ? ")" : ">)";
    limit();
    auto pid = parameter(std::move(bounds), std::move(description));
    auto type = parameter(pid).type;
    if (result.bounds.type) {
        (*this)[type].origin = (*this)[result.bounds.type].origin;
    }
    (*this)[type].arguments = std::move(arguments);
    (*this)[type].associated = std::move(bindings);
    constructed_.emplace(std::move(key), type);
    return type;
}

TypeId Types::representation(TypeId type, unsigned depth) {
    auto id = opaque_id(type);
    if (!id) {
        return type;
    }
    if (auto found = representations_.find(type.value); found != representations_.end()) {
        return found->second;
    }
    if (depth > 256) {
        throw std::length_error("opaque result representation depth limit (256)");
    }
    const auto& result = opaque(id);
    if (result.failed || !result.implementation) {
        return {};
    }
    auto environment = result_environment(result, (*this)[type].arguments);
    auto underlying = substitute(result.implementation, environment);
    // Peel only forwarding results. The arguments of a generic container remain
    // logical for conformance selection, reflection and destructor specialization.
    auto concrete = representation(underlying, depth + 1);
    representations_.emplace(type.value, concrete);
    return concrete;
}
} // namespace yugo::sem

namespace yugo::detail {
sem::TypeId Collector::declare_opaque_result(NodeId id, sem::Function& function) {
    const auto declaration = node(id);
    auto where = declaration.return_type();
    const auto syntax = node(where);
    if (function.requirement || function.primitive != sem::Primitive::None || !declaration.body() ||
        (syntax.marks & Optional) || syntax.modifiers ||
        (declaration.modifiers & (Async | CompileTime | Suspend)) ||
        (declaration.marks & Generator)) {
        error(where, "E0310",
              "'some' needs an ordinary synchronous function or method with a body");
        return {};
    }
    auto errors = c_.diagnostics.error_count();
    sem::OpaqueResult result;
    result.syntax = where;
    result.producer = function.qualified_name;
    result.symbol = function.symbol;
    result.formals = function.generics;
    auto& bounds = result.bounds;
    bounds.syntax = where;
    auto protocol_node = syntax.dynamic_protocol();
    auto spelling = name(node(protocol_node).name);
    auto& types = sem_.types;
    if (spelling == "Call" || spelling == "CallMut" || spelling == "CallOnce") {
        bounds.callable = resolve_callable(where);
        if (!bounds.callable) {
            return {};
        }
        check_public_associated_type(bounds.callable, where, false, declaration.modifiers);
    } else {
        auto found = protocol_names_.find(lookup_key(spelling, where));
        if (found == protocol_names_.end() || sem_.protocols[found->second.value].effect) {
            error(protocol_node, "E0310",
                  "'some' requires one declared protocol or callable contract");
            return {};
        }
        auto pid = found->second;
        const auto& protocol = sem_.protocols[pid.value];
        visible(protocol.syntax, where);
        if (exposes(declaration.modifiers, node(protocol.syntax).modifiers)) {
            error(protocol_node, "E0242", "the result protocol must be as visible as the function");
        }
        bounds.display_name = protocol.name;
        bounds.protocols.push_back(pid);
        inherit_capabilities(bounds);
        if (bounds.reflection.read || bounds.const_value || bounds.bitwise_copyable ||
            bounds.zero_valid || bounds.any_bits_valid ||
            !types.protocol_constants[pid.value].empty()) {
            error(protocol_node, "E0310",
                  "opaque results do not support structural capabilities or associated constants");
        }
        std::unordered_set<uint32_t> required, seen;
        for (auto member : types.protocol_associated[pid.value]) {
            const auto& associated = types.associated_types[member.value];
            if (associated.bounds.effect_row) {
                error(protocol_node, "E0310", "an opaque result cannot bind an associated effect");
                return {};
            }
            required.insert(associated.name.value);
        }
        for (auto binding : c_.ast.children(where)) {
            auto member = node(binding).name;
            if (!required.contains(member.value)) {
                error(binding, "E0313", "unknown associated type '" + name(member) + "'");
            } else if (!seen.insert(member.value).second) {
                error(binding, "E0313", "duplicate binding for '" + name(member) + "'");
            } else {
                auto type = resolve_type(node(binding).annotation());
                if (type) {
                    check_public_associated_type(type, binding, false, declaration.modifiers);
                    result.bindings.push_back({member, name(member), binding, type});
                }
            }
        }
        for (auto member : types.protocol_associated[pid.value]) {
            const auto& associated = types.associated_types[member.value];
            if (seen.insert(associated.name.value).second) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0313",
                                     "bind associated type '" + name(associated.name) +
                                         "' explicitly in this opaque result",
                                     syntax.span,
                                     {{node(associated.syntax).span, "required here"}},
                                     {},
                                     {}});
            }
        }
    }
    std::unordered_set<uint32_t> seen;
    for (auto capability : c_.ast.children(syntax.constraints)) {
        auto value = name(node(capability).name);
        if (node(capability).marks & MaybeScoped) {
            error(capability, "E0217", "opaque results must be owned");
        } else if (!seen.insert(node(capability).name.value).second ||
                   (value != "Copyable" && value != "Send" && value != "Sync")) {
            error(capability, "E0310", "expected distinct Copyable, Send or Sync refinements");
        } else {
            bounds.copyable |= value == "Copyable";
            bounds.send |= value == "Send";
            bounds.sync |= value == "Sync";
        }
    }
    if (failed_since(errors)) {
        return {};
    }
    auto type = types.declare_opaque(std::move(result));
    types[type].origin = syntax.span;
    function.opaque_result = types.opaque_id(type);
    return type;
}

void Collector::check_opaque_headers() {
    auto& types = sem_.types;
    for (auto id : opaque_functions_) {
        check_cancelled(c_.options.cancel);
        const auto& producer = sem_.functions[id.value];
        const auto& result = types.opaque(producer.opaque_result);
        if (producer.poisoned || result.bounds.callable) {
            continue;
        }
        auto pid = result.bounds.protocols.front();
        const auto& protocol = sem_.protocols[pid.value];
        if (protocol.poisoned) {
            continue;
        }
        for (auto member : types.protocol_associated[pid.value]) {
            const auto& associated = types.associated_types[member.value];
            const auto& bindings = types[producer.result].associated;
            auto found = bindings.find(associated.name.value);
            if (found == bindings.end()) {
                error(result.syntax, "E0313",
                      "missing associated type '" + name(associated.name) + "'");
                continue;
            }
            auto binding = found->second;
            auto bound = types.parameter(associated.bounds, name(associated.name));
            if (binding.type == builtin(mir::Builtin::Never) ||
                meta::compile_only(types, binding.type) || types.scoped(binding.type) ||
                !types.sized(binding.type) ||
                !types.holds({binding.syntax, binding.type, {}, bound})) {
                error(binding.syntax, "E0313", "associated type does not meet its declared bounds");
            }
        }
        for (auto ancestor : protocol.closure) {
            const auto& parent = sem_.protocols[ancestor.value];
            auto self = std::get<sem::ParameterId>(types[parent.self].data);
            check_where_constraints(parent.constraints, {{self.value, {producer.result, {}}}},
                                    result.syntax);
        }
        for (auto requirement : protocol.inherited_requirements) {
            const auto& method = sem_.functions[requirement.value];
            if (method.poisoned || method.generics.empty()) {
                continue;
            }
            sem::Substitution environment{{method.generics.front().value, {producer.result, {}}}};
            auto nested_self = [&](sem::TypeId input) {
                auto type = types.substitute(input, environment);
                return type != producer.result &&
                       sem::walk_result(types, type, false, [&](sem::TypeId child, SourceSpan) {
                           return child == producer.result;
                       });
            };
            if (nested_self(method.result) ||
                std::any_of(method.parameters.begin(), method.parameters.end(),
                            [&](const auto& parameter) { return nested_self(parameter.type); })) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0310",
                     "opaque results cannot implement requirements with nested Self",
                     node(result.syntax).span,
                     {{method.span, "this requirement wraps Self"}},
                     {},
                     {}});
            }
        }
    }
}

void Collector::opaque_return(NodeId statement) {
    const auto& function = sem_.functions[function_.value];
    auto& result = sem_.types.opaque(function.opaque_result);
    auto operand = node(statement).operand();
    if (!operand) {
        c_.diagnostics.emit({Severity::Error,
                             "E0208",
                             "an opaque result needs a return value",
                             node(statement).span,
                             {{node(result.syntax).span, "declared result"}},
                             {},
                             {}});
        return;
    }
    auto context =
        result.bounds.callable && incomplete_closure(operand) ? function.result : sem::TypeId{};
    auto actual = sem_.types.substitute(resolved_result_type(expression(operand, context)), {});
    require_owned(operand);
    if (!actual || info(operand).no_completion || actual == builtin(mir::Builtin::Never)) {
        return;
    }
    if (!result.implementation) {
        result.first_return = operand;
        result.implementation = actual;
    } else if (result.implementation != actual) {
        c_.diagnostics.emit({Severity::Error,
                             "E0311",
                             "all returns must have the same opaque implementation, found '" +
                                 type_name(actual) + "'",
                             node(operand).span,
                             {{node(result.first_return).span,
                               "first return has type '" + type_name(result.implementation) + "'"},
                              {node(result.syntax).span, "one implementation is required here"}},
                             {"use one construction site or a named enum for alternatives"},
                             {}});
    }
}

void Collector::finish_opaque_results() {
    if (opaque_functions_.empty()) {
        return;
    }
    auto& types = sem_.types;
    struct Edge {
        sem::OpaqueResultId target;
        SourceSpan field;
        bool indirect;
    };
    struct Definition {
        enum State { Pending, Checking, Checked, Failed } state = Pending;
        unsigned height = 0;
        std::vector<Edge> dependencies;
    };
    std::unordered_map<uint32_t, Definition> graph;
    size_t edges = 0;
    for (auto id : opaque_functions_) {
        check_cancelled(c_.options.cancel);
        const auto& function = sem_.functions[id.value];
        auto& data = types.opaque(function.opaque_result);
        auto& entry = graph[function.opaque_result.value];
        auto actual = data.implementation;
        if (function.poisoned || function.body_errors) {
            entry.state = Definition::Failed;
            continue;
        }
        if (function.staged || function.has_static_regions || function.dependent_metadata) {
            error(data.syntax, "E0310", "a staged function cannot choose an opaque result");
        } else if (!actual) {
            error(data.syntax, "E0312",
                  "no completing return determines this opaque result, use 'Never' for a diverging "
                  "function");
        } else {
            std::unordered_map<uint32_t, SourceSpan> storage;
            sem::walk_result(types, actual, true, [&](sem::TypeId type, SourceSpan field) {
                if (types.opaque_id(type)) {
                    if (type != actual && !field.file) {
                        field = node(data.first_return).span;
                    }
                    storage.emplace(type.value, field);
                }
                return false;
            });
            bool evidence =
                sem::walk_result(types, actual, false, [&](sem::TypeId type, SourceSpan) {
                    if (auto dependency = types.opaque_id(type)) {
                        if (++edges > 65536) {
                            throw std::length_error("opaque definition dependency limit (65536)");
                        }
                        auto location = storage.find(type.value);
                        entry.dependencies.push_back(
                            {dependency,
                             location == storage.end() ? SourceSpan{} : location->second,
                             location == storage.end()});
                    }
                    if (types[type].kind != sem::TypeKind::Parameter) {
                        return false;
                    }
                    const auto& parameter =
                        types.parameter(std::get<sem::ParameterId>(types[type].data));
                    return bool(parameter.evidence) || parameter.effect_row;
                });
            if (evidence) {
                error(data.first_return, "E0310",
                      "an opaque result cannot depend on a hidden effect handler or row");
            } else {
                continue;
            }
        }
        entry.state = Definition::Failed;
    }

    // Follow declaration recipes, never the runtime call graph or an unbounded
    // sequence of progressively larger substitutions.
    std::vector<Edge> path;
    auto check = [&](auto&& self, sem::OpaqueResultId id) -> bool {
        check_cancelled(c_.options.cancel);
        if (path.size() > 256) {
            throw std::length_error("opaque definition depth limit (256)");
        }
        auto& entry = graph.at(id.value);
        auto& data = types.opaque(id);
        if (entry.state == Definition::Checking) {
            auto first = std::find_if(path.begin(), path.end(),
                                      [&](auto edge) { return edge.target == id; });
            bool indirect = false;
            SourceSpan field;
            Diagnostic diagnostic{Severity::Error,
                                  "E0314",
                                  "cyclic opaque result definition",
                                  node(data.first_return).span,
                                  {},
                                  {"use a helper with a named result to break the cycle"},
                                  {}};
            for (auto it = first; it != path.end(); ++it) {
                indirect |= it->indirect;
                if (it->field.file) {
                    field = it->field;
                }
                const auto& target = types.opaque(it->target);
                if (diagnostic.labels.size() < 8) {
                    diagnostic.labels.push_back(
                        {node(target.syntax).span, "result of '" + target.producer + "'"});
                }
            }
            if (!indirect && field.file) {
                diagnostic.code = "E0205";
                diagnostic.message = "opaque result contains itself by value";
                diagnostic.labels.push_back({field, "recursive field or capture"});
            }
            c_.diagnostics.emit(std::move(diagnostic));
            return false;
        }
        if (entry.state != Definition::Pending) {
            return entry.state == Definition::Checked;
        }
        entry.state = Definition::Checking;
        for (auto edge : entry.dependencies) {
            path.push_back(edge);
            bool valid = self(self, edge.target);
            path.pop_back();
            if (!valid) {
                entry.state = Definition::Failed;
                return false;
            }
            // A chain may already have been checked from the leaves upwards.
            entry.height = std::max(entry.height, 1 + graph.at(edge.target.value).height);
            if (entry.height > 256) {
                error(data.syntax, "E0252", "opaque definition depth exceeds 256");
                entry.state = Definition::Failed;
                return false;
            }
        }
        auto actual = data.implementation;
        auto fail = [&](std::string message, NodeId where) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0313",
                                 std::move(message),
                                 node(data.first_return).span,
                                 {{node(where).span, "required by this opaque result"}},
                                 {},
                                 {}});
            entry.state = Definition::Failed;
            return false;
        };
        if (types.scoped(actual)) {
            error(data.first_return, "E0217",
                  "an opaque result cannot hold a borrowed or scoped value");
            entry.state = Definition::Failed;
            return false;
        }
        auto bound = std::get<sem::ParameterId>(types[data.bounds.type].data);
        if (meta::compile_only(types, actual) || !types.holds({data.syntax, actual, {}, bound})) {
            return fail("'" + type_name(actual) + "' does not satisfy '" +
                            type_name(data.bounds.type) + "'",
                        data.syntax);
        }
        for (const auto& binding : data.bindings) {
            auto projected = types.projection(actual, binding.member, binding.name);
            if (types.substitute(projected, {}) != types.substitute(binding.type, {})) {
                return fail("opaque result requires '" + binding.name + " = " +
                                type_name(binding.type) + "', found '" + type_name(projected) + "'",
                            binding.syntax);
            }
        }
        entry.state = Definition::Checked;
        return true;
    };
    for (auto id : opaque_functions_) {
        auto& function = sem_.functions[id.value];
        if (!check(check, function.opaque_result)) {
            types.opaque(function.opaque_result).failed = true;
            function.body_errors = true;
        }
    }
}
} // namespace yugo::detail
