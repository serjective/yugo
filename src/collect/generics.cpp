#include "collect.h"
#include "yugo/cfg/c_abi.h"
#include <algorithm>
#include <optional>

namespace yugo::detail {
sem::ParameterId Collector::generic_parameter(Atom atom) const {
    for (auto id : generic_context_) {
        if (sem_.types.parameter(id).name == atom) {
            return id;
        }
    }
    return {};
}
std::vector<sem::ParameterId> Collector::declare_generics(NodeId id,
                                                          std::vector<sem::ParameterId> outer) {
    generic_context_ = std::move(outer);
    auto inherited = generic_context_.size();
    auto declarations = c_.ast.children(node(id).generics);
    // Allocate identities first: callable signatures may mention a later result
    // parameter, e.g. F: CallOnce<() -> R>, R: Send.
    for (auto syntax_id : declarations) {
        auto syntax = node(syntax_id);
        if (generic_parameter(syntax.name) || sem_.types.named(name(syntax.name)) ||
            reserved_type_name(name(syntax.name))) {
            error(syntax_id, "E0250",
                  "generic parameter conflicts with a type or another parameter");
        }
        sem::GenericParameter parameter;
        parameter.syntax = syntax_id;
        parameter.name = syntax.name;
        parameter.size = syntax.marks & ValueParameter;
        parameter.effect_row = syntax.effect_parameter();
        parameter.brand = syntax.extent_parameter();
        generic_context_.push_back(sem_.types.parameter(std::move(parameter), name(syntax.name)));
        declared_parameters_.push_back(generic_context_.back());
    }
    for (size_t i = 0; i < declarations.size(); ++i) {
        auto syntax_id = declarations[i];
        auto syntax = node(syntax_id);
        auto parameter_id = generic_context_[inherited + i];
        auto parameter = sem_.types.parameter(parameter_id);
        auto constraints = c_.ast.children(syntax.annotation());
        if (parameter.brand) {
            auto kind = node(id).kind;
            if (kind != NodeKind::Function && kind != NodeKind::Struct && kind != NodeKind::Enum) {
                error(syntax_id, "E0292",
                      "extent parameters are declared on functions, methods, structs and enums");
            } else if (!constraints.empty()) {
                error(syntax.annotation(), "E0292", "an extent parameter takes no bounds");
            }
            continue;
        }
        if (parameter.effect_row) {
            if (node(id).kind != NodeKind::Function) {
                error(syntax_id, "E0713", "effect variables are declared on functions and methods");
            } else if (!constraints.empty()) {
                error(syntax.annotation(), "E0713", "an effect variable takes no bounds");
            }
            continue;
        }
        if (parameter.size) {
            auto written = constraints.size() == 1 ? name(node(constraints[0]).name) : "";
            if (written == "Bool") {
                if (node(id).kind != NodeKind::Function) {
                    error(syntax_id, "E0250",
                          "a 'const name: Bool' parameter is declared on a function or method");
                }
                parameter.boolean = true; // The copy is stored back below.
                sem_.types.parameter(parameter_id).boolean = true;
            } else if (written != "Int") {
                error(syntax_id, "E0250",
                      "a constant parameter is declared 'const N: Int' or 'const flag: Bool'");
            }
        } else {
            for (auto constraint : constraints) {
                auto spelling = name(node(constraint).name);
                if (node(constraint).marks & MaybeScoped) {
                    if (node(id).kind != NodeKind::Function && node(id).kind != NodeKind::Struct) {
                        error(constraint, "E0262",
                              "'?Owned' is supported on function and struct parameters");
                    }
                    if (parameter.maybe_scoped) {
                        error(constraint, "E0262", "duplicate '?Owned' bound");
                    }
                    parameter.maybe_scoped = true;
                    continue;
                }
                if (node(constraint).op == TokenKind::Question && spelling == "Storable") {
                    if (node(id).kind != NodeKind::Function && node(id).kind != NodeKind::Struct) {
                        error(constraint, "E0262",
                              "'?Storable' is supported on function and struct parameters");
                    }
                    if (parameter.any_scoped) {
                        error(constraint, "E0262", "duplicate '?Storable' bound");
                    }
                    parameter.maybe_scoped = true;
                    parameter.any_scoped = true;
                    continue;
                }
                if (node(constraint).op == TokenKind::Question && spelling == "Movable") {
                    if (node(id).kind != NodeKind::Function && node(id).kind != NodeKind::Struct) {
                        error(constraint, "E0262",
                              "'?Movable' is supported on function and struct parameters");
                    }
                    if (parameter.maybe_immovable) {
                        error(constraint, "E0262", "duplicate '?Movable' bound");
                    }
                    parameter.maybe_immovable = true;
                    continue;
                }
                if (spelling == "Call" || spelling == "CallMut" || spelling == "CallOnce") {
                    if (parameter.callable) {
                        error(constraint, "E0262", "a parameter has one callable signature bound");
                    }
                    parameter.callable = resolve_callable(constraint);
                    continue;
                }
                if (node(constraint).marks & Unsized) {
                    if (parameter.unsized) {
                        error(constraint, "E0257", "duplicate '?Sized' bound");
                    }
                    parameter.unsized = true;
                    continue;
                }
                if (!c_.ast.children(constraint).empty()) {
                    error(constraint, "E0250", "protocol constraints do not take type arguments");
                }
                if (spelling == "ConstValue") {
                    parameter.const_value = true;
                    parameter.copyable = true;
                } else if (spelling == "BitwiseCopyable" || spelling == "Copyable") {
                    parameter.copyable = true;
                    parameter.bitwise_copyable |= spelling == "BitwiseCopyable";
                } else if (sem::reflection_marker(spelling).read) {
                    parameter.reflection.merge(sem::reflection_marker(spelling));
                } else if (spelling == "Send" || spelling == "Sync") {
                    parameter.send |= spelling == "Send";
                    parameter.sync |= spelling == "Sync";
                } else if (spelling == "AtomicValue" || spelling == "AtomicInteger") {
                    parameter.atomic_value = true;
                    parameter.atomic_integer |= spelling == "AtomicInteger";
                    parameter.copyable = true;
                    parameter.bitwise_copyable = true;
                } else if (spelling == "IntegerBits" || spelling == "FloatingBits") {
                    parameter.integer_bits |= spelling == "IntegerBits";
                    parameter.floating_bits |= spelling == "FloatingBits";
                    parameter.copyable = true;
                    parameter.bitwise_copyable = true;
                } else if (spelling == "ZeroValid") {
                    parameter.zero_valid = true;
                } else if (spelling == "Thin") {
                    parameter.thin = true;
                } else if (spelling == "AnyBitsValid") {
                    parameter.any_bits_valid = parameter.zero_valid = true;
                    parameter.copyable = parameter.bitwise_copyable = true;
                } else {
                    auto found = protocol_names_.find(lookup_key(spelling, constraint));
                    if (found == protocol_names_.end()) {
                        error(constraint, "E0250",
                              "unknown protocol constraint '" + spelling + "'");
                    } else {
                        visible(sem_.protocols[found->second.value].syntax, constraint);
                        parameter.protocols.push_back(found->second);
                    }
                }
            }
            auto bound = [&](const char* spelling) {
                auto protocol = protocol_names_.find(spelling);
                return protocol != protocol_names_.end() &&
                       std::any_of(parameter.protocols.begin(), parameter.protocols.end(),
                                   [&](auto declared) {
                                       const auto& closure = sem_.protocols[declared.value].closure;
                                       return std::find(closure.begin(), closure.end(),
                                                        protocol->second) != closure.end();
                                   });
            };
            // Without such a bound, `?Owned` admits Copyable read-only views: the payload
            // of a container of views, never a guard, callable or exclusive view.
            bool scoped_protocol =
                std::any_of(parameter.protocols.begin(), parameter.protocols.end(),
                            [&](auto protocol) { return sem_.protocols[protocol.value].scoped; });
            if (parameter.maybe_scoped && scoped_protocol && !parameter.callable &&
                !bound("core.Future") && !bound("core.Iterator")) {
                // Stored payloads retain their existing readonly storage restriction.
                // Function parameters remain opaque: their from contracts lend the
                // receiver as well as captured data, including owned instantiations.
                parameter.view_only = node(id).kind == NodeKind::Struct;
            } else if (parameter.maybe_scoped && !parameter.any_scoped && !parameter.callable &&
                       !bound("core.Future") && !bound("core.Format") && !bound("core.Iterator")) {
                parameter.view_only = true;
            } else if (parameter.maybe_scoped && !parameter.any_scoped &&
                       node(id).kind == NodeKind::Struct && !bound("core.Iterator")) {
                error(syntax_id, "E0262",
                      "'?Owned' on a struct parameter admits views only; remove its callable or "
                      "protocol bounds");
            }
        }
        inherit_capabilities(parameter);
        sem_.types.parameter(parameter_id) = std::move(parameter);
    }
    return generic_context_;
}
namespace {
std::optional<sem::SizeOperator> size_operator(TokenKind op) {
    switch (op) {
    case TokenKind::Plus:
        return sem::SizeOperator::Add;
    case TokenKind::Minus:
        return sem::SizeOperator::Subtract;
    case TokenKind::Star:
        return sem::SizeOperator::Multiply;
    case TokenKind::Slash:
        return sem::SizeOperator::Divide;
    case TokenKind::Percent:
        return sem::SizeOperator::Remainder;
    default:
        return std::nullopt;
    }
}
} // namespace
bool Collector::size_arithmetic(NodeId id) const {
    const auto& syntax = c_.ast[id];
    if (syntax.kind != NodeKind::Binary || !size_operator(syntax.op)) {
        return false;
    }
    std::vector<NodeId> stack{syntax.lhs(), syntax.rhs()};
    for (size_t steps = 0; !stack.empty() && steps < 4096; ++steps) {
        auto leaf = stack.back();
        stack.pop_back();
        const auto& part = c_.ast[leaf];
        if (part.kind == NodeKind::Binary && size_operator(part.op)) {
            stack.push_back(part.lhs());
            stack.push_back(part.rhs());
        } else if (part.kind == NodeKind::Type || part.kind == NodeKind::TypeMember ||
                   part.kind == NodeKind::Member) {
            return true;
        } else if (part.kind == NodeKind::Name && c_.ast.children(leaf).empty()) {
            auto parameter = generic_parameter(part.name);
            if (parameter && sem_.types.parameter(parameter).size) {
                return true;
            }
        }
    }
    return false;
}
// A + - * chain as one sum, so it may pass below zero on the way (`N - 1 + 1` is N); / and %
// take whole, nonnegative sizes.
bool Collector::size_sum(NodeId id, sem::SizeExpression& out) {
    const auto& syntax = node(id);
    auto op = syntax.kind == NodeKind::Binary ? size_operator(syntax.op) : std::nullopt;
    if (!op) {
        auto errors = c_.diagnostics.error_count();
        auto size = resolve_size(id);
        if (c_.diagnostics.error_count() != errors) {
            return false;
        }
        out = sem_.types.size_sum(size);
        return true;
    }
    if (*op == sem::SizeOperator::Divide || *op == sem::SizeOperator::Remainder) {
        auto errors = c_.diagnostics.error_count();
        auto lhs = resolve_size(syntax.lhs());
        auto rhs = resolve_size(syntax.rhs());
        if (c_.diagnostics.error_count() != errors) {
            return false;
        }
        auto result = sem_.types.size_operation(*op, lhs, rhs);
        if (auto problem = sem_.types.invalid_problem(result); !problem.empty()) {
            error(id, "E0215", problem);
            return false;
        }
        out = sem_.types.size_sum(result);
        return true;
    }
    sem::SizeExpression lhs, rhs;
    if (!size_sum(syntax.lhs(), lhs) || !size_sum(syntax.rhs(), rhs)) {
        return false;
    }
    std::string problem;
    if (!sem_.types.combine_sums(*op, lhs, rhs, out, problem)) {
        error(id, "E0215", problem);
        return false;
    }
    return true;
}
// The argument for a `const flag: Bool` parameter. There is no arithmetic on flags and
// nothing to infer one from: the caller writes the value or forwards its own parameter.
sem::Size Collector::resolve_flag(NodeId id) {
    const auto syntax = node(id);
    if (syntax.kind == NodeKind::Boolean) {
        return {syntax.op == TokenKind::True ? uint64_t{1} : uint64_t{0}, {}};
    }
    if ((syntax.kind == NodeKind::Name || syntax.kind == NodeKind::Type) &&
        c_.ast.children(id).empty()) {
        auto parameter = generic_parameter(syntax.name);
        if (parameter && sem_.types.parameter(parameter).boolean) {
            if (auto found = expansion_substitutions_.find(parameter.value);
                found != expansion_substitutions_.end()) {
                return found->second.size;
            }
            return {0, parameter};
        }
        meta::ConstantId constant;
        if (auto binding = constant_binding(syntax.name)) {
            if (auto found = c_.metaprogramming.resolved.find(binding.value);
                found != c_.metaprogramming.resolved.end()) {
                constant = found->second;
            }
        } else if (!parameter) {
            constant = named_constant(name(syntax.name), id);
        }
        if (constant && c_.metaprogramming[constant].type == builtin(mir::Builtin::Bool)) {
            return {c_.metaprogramming[constant].integer ? uint64_t{1} : uint64_t{0}, {}};
        }
    }
    error(id, "E0250",
          "this generic argument must be `true`, `false`, a Bool constant or a Bool parameter");
    return {};
}
sem::Size Collector::resolve_size(NodeId id) {
    if (size_arithmetic(id)) {
        sem::SizeExpression sum;
        if (!size_sum(id, sum)) {
            return {};
        }
        auto size = sem_.types.size_of_sum(std::move(sum));
        if (auto problem = sem_.types.invalid_problem(size); !problem.empty()) {
            error(id, "E0215", problem);
            return {};
        }
        return size;
    }
    if (constant_headers_ready_) {
        const auto syntax = node(id);
        sem::TypeId owner;
        Atom member;
        if (syntax.kind == NodeKind::Member) {
            owner = expression_type(syntax.base());
            member = syntax.name;
        } else if (syntax.kind == NodeKind::TypeMember) {
            owner = resolve_type(syntax.projected_base());
            member = syntax.name;
        } else if (syntax.kind == NodeKind::Type || syntax.kind == NodeKind::Name) {
            auto spelling = name(syntax.name);
            auto dot = spelling.rfind('.');
            if (dot != std::string::npos) {
                auto prefix = spelling.substr(0, dot);
                member = c_.atoms.intern(spelling.substr(dot + 1));
                if (prefix == "Self") {
                    owner = self_type_;
                } else if (auto parameter = generic_parameter(c_.atoms.intern(prefix));
                           parameter && !sem_.types.parameter(parameter).size) {
                    owner = sem_.types.parameter(parameter).type;
                } else {
                    auto root = prefix.substr(0, prefix.find('.'));
                    if (root == "Self" || generic_parameter(c_.atoms.intern(root))) {
                        owner = resolve_named_type(prefix, {}, id);
                    } else {
                        owner = named_type(prefix, id);
                    }
                }
            } else if (self_type_ && select_constant(self_type_, syntax.name, id, false)) {
                owner = self_type_;
                member = syntax.name;
            }
        }
        if (owner && select_constant(owner, member, id, false)) {
            auto type = associated_constant_reference(id, owner, member);
            if (type != sem_.types.named("Int")) {
                error(id, "E0215", "an associated size constant must have type Int");
                return {};
            }
            auto size = sem_.types.constant_size(owner, member, id);
            if (size.parameter && sem_.types.parameter(size.parameter).constant_owner) {
                sem_.types.parameter(size.parameter).display_name =
                    type_name(owner) + "." + name(member);
            }
            if (auto problem = sem_.types.invalid_problem(size); !problem.empty()) {
                error(id, "E0215", problem);
            }
            return size;
        }
    }
    if (node(id).kind == NodeKind::Integer) {
        bool valid;
        auto value = magnitude(id, valid);
        if (valid && value > INT64_MAX) {
            error(id, "E0215", "size argument must fit a nonnegative Int");
        }
        return {value, {}};
    }
    if (node(id).kind == NodeKind::Name || node(id).kind == NodeKind::Type) {
        auto parameter = generic_parameter(node(id).name);
        if (parameter && sem_.types.parameter(parameter).boolean && c_.ast.children(id).empty()) {
            error(id, "E0215", "'" + name(node(id).name) + "' is a Bool parameter, not a size");
            return {};
        }
        if (parameter && sem_.types.parameter(parameter).size && c_.ast.children(id).empty()) {
            if (auto found = expansion_substitutions_.find(parameter.value);
                found != expansion_substitutions_.end()) {
                return found->second.size;
            }
            return {0, parameter};
        }
        // A named Int constant (`tile.side`), as array extents accept: in a type argument list
        // a bare name parses as a type.
        if (c_.ast.children(id).empty()) {
            meta::ConstantId constant;
            if (auto binding = constant_binding(node(id).name)) {
                if (auto found = c_.metaprogramming.resolved.find(binding.value);
                    found != c_.metaprogramming.resolved.end()) {
                    constant = found->second;
                }
            } else {
                constant = named_constant(name(node(id).name), id);
            }
            if (constant && sem_.types.integer(c_.metaprogramming[constant].type)) {
                auto value = c_.metaprogramming[constant].integer;
                if (value <= INT64_MAX) {
                    return {value, {}};
                }
                error(id, "E0215", "size must fit a nonnegative Int");
                return {};
            }
        }
    }
    if (node(id).kind != NodeKind::Type) {
        meta::ConstantId result;
        try {
            if (!generic_context_.empty() && expansion_substitutions_.empty()) {
                auto saved = constant_context_;
                auto saved_size = checking_size_;
                auto errors = c_.diagnostics.error_count();
                ++constant_context_;
                checking_size_ = true;
                sem::TypeId type;
                try {
                    type = expression(id, sem_.types.named("Int"));
                } catch (...) {
                    constant_context_ = saved;
                    checking_size_ = saved_size;
                    throw;
                }
                constant_context_ = saved;
                checking_size_ = saved_size;
                if (c_.diagnostics.error_count() != errors) {
                    return {};
                }
                mismatch(id, sem_.types.named("Int"), type);
                if (c_.diagnostics.error_count() != errors) {
                    return {};
                }
                if (type && constant_depends(id)) {
                    sem::Substitution environment;
                    for (auto parameter : generic_context_) {
                        const auto& metadata = sem_.types.parameter(parameter);
                        environment.emplace(parameter.value,
                                            metadata.size ? sem::Argument{{}, {0, parameter}}
                                                          : sem::Argument{metadata.type, {}});
                    }
                    return constant_extent(id, environment);
                }
            }
            result = evaluate_constant(id, sem_.types.named("Int"));
        } catch (const meta::Failure& failure) {
            c_.diagnostics.emit(
                {Severity::Error, "E0215", failure.what(), failure.span, failure.trace, {}, {}});
            return {};
        }
        if (result) {
            auto value = c_.metaprogramming[result].integer;
            if (value <= INT64_MAX) {
                return {value, {}};
            }
            error(id, "E0215", "size must fit a nonnegative Int");
            return {};
        }
    }
    error(id, "E0215",
          "size must be a nonnegative integer, a named Int constant, a size parameter or "
          "arithmetic over them (+ - * / %)");
    return {};
}
sem::Size Collector::constant_extent(NodeId id, const sem::Substitution& environment) {
    struct Restore {
        sem::Substitution& target;
        sem::Substitution saved;
        ~Restore() {
            target = std::move(saved);
        }
    } restore{constant_substitutions_, std::move(constant_substitutions_)};
    constant_substitutions_ = environment;
    meta::Request request(c_.metaprogramming);
    auto term = predicate_term(id);
    if (term.value && !term.symbolic) {
        auto value = c_.metaprogramming[term.value];
        if (value.type != sem_.types.named("Int")) {
            throw meta::Failure(node(id).span, "a size must be an Int");
        }
        if (value.integer > INT64_MAX) {
            throw meta::Failure(node(id).span,
                                "a size must be a nonnegative Int, not " +
                                    std::to_string(static_cast<int64_t>(value.integer)));
        }
        return {value.integer, {}};
    }
    auto size = sem_.types.constant_extent(id, environment, std::move(term.key));
    if (size.parameter && node(id).kind == NodeKind::Directive &&
        sem_.types.parameter(size.parameter).display_name == "constant extent") {
        auto text = std::string(c_.sources.text(node(id).span));
        if (!text.empty() && text.size() <= 80) {
            sem_.types.parameter(size.parameter).display_name = std::move(text);
        }
    }
    return size;
}
bool Collector::satisfies(sem::TypeId type, sem::ProtocolId protocol) {
    if (!type) {
        return false;
    }
    if (sem_.types.structural(type)) {
        return sem_.types.conforms(type, protocol);
    }
    auto metadata = sem_.types[type];
    if (metadata.kind == sem::TypeKind::Parameter) {
        auto constraints =
            sem_.types.parameter(std::get<sem::ParameterId>(metadata.data)).protocols;
        return std::any_of(constraints.begin(), constraints.end(), [&](auto constraint) {
            const auto& closure = sem_.protocols[constraint.value].closure;
            return std::find(closure.begin(), closure.end(), protocol) != closure.end();
        });
    }
    if (metadata.definition) {
        metadata = sem_.types[metadata.definition];
    }
    return std::any_of(metadata.protocols.begin(), metadata.protocols.end(),
                       [&](auto constraint) {
                           const auto& closure = sem_.protocols[constraint.value].closure;
                           return std::find(closure.begin(), closure.end(), protocol) !=
                                  closure.end();
                       }) ||
           sem_.types.conditionally_conforms(type, protocol);
}
bool Collector::thin_pointee(sem::TypeId type) {
    if (sem_.types.sized(type) || type == builtin(mir::Builtin::Void) ||
        cfg::c_pointer_only(sem_.types, type)) {
        return true;
    }
    if (sem_.types[type].kind != sem::TypeKind::Parameter) {
        return false;
    }
    const auto& parameter = sem_.types.parameter(std::get<sem::ParameterId>(sem_.types[type].data));
    return parameter.unsized && parameter.thin;
}
bool Collector::holds_incomplete(sem::TypeId type) {
    std::vector<sem::TypeId> pending{type};
    std::unordered_set<uint32_t> visited;
    while (!pending.empty() && visited.size() < 4096) {
        auto current = pending.back();
        pending.pop_back();
        if (!sem_.types.valid(current) || !visited.insert(current.value).second) {
            continue;
        }
        if (incomplete(current)) {
            return true;
        }
        switch (sem_.types[current].kind) {
        case sem::TypeKind::Record:
        case sem::TypeKind::Tuple:
            for (const auto& field : sem_.types.record(current).fields) {
                pending.push_back(field.type);
            }
            break;
        case sem::TypeKind::Enum:
            for (const auto& variant : sem_.types.enumeration(current).variants) {
                pending.push_back(variant.payload);
            }
            break;
        case sem::TypeKind::Array:
            pending.push_back(sem_.types.array(current).element);
            break;
        case sem::TypeKind::Owner:
            pending.push_back(sem_.types.owner(current).element);
            break;
        case sem::TypeKind::Reference:
        case sem::TypeKind::Pointer:
            pending.push_back(sem_.types.pointer(current).element);
            break;
        case sem::TypeKind::Span:
            pending.push_back(sem_.types.span(current).element);
            break;
        case sem::TypeKind::Cell:
            pending.push_back(sem_.types.cell(current).element);
            break;
        case sem::TypeKind::ManualStorage:
            pending.push_back(sem_.types.manual_storage(current).element);
            break;
        default:
            break;
        }
    }
    return false;
}

void Collector::check_constraints(sem::ParameterId id, const sem::Argument& argument, NodeId where,
                                  bool conformance) {
    if (!headers_complete_) {
        pending_constraints_.push_back({id, argument, where, conformance});
        return;
    }
    const auto& parameter = sem_.types.parameter(id);
    // An effect variable's argument is an effect set, not a stored value.
    if (parameter.size || parameter.effect_row || !argument.type) {
        return;
    }
    // A thin pointee may be Void: `*mut Void` is C's `void *`.
    bool thin = parameter.unsized && parameter.thin;
    if ((argument.type == builtin(mir::Builtin::Void) && !thin) ||
        argument.type == builtin(mir::Builtin::Never) ||
        (!parameter.maybe_scoped && sem_.types.scoped(argument.type) &&
         !(conformance && !scoped_beyond_view_parameters(argument.type)))) {
        error(where, "E0250", "generic payload arguments must be owned, storable types");
        return;
    }
    bool batch = gpu_batch_ && id == gpu_submit_batch_ && argument.type == gpu_batch_;
    if (parameter.view_only && !cfg::heap_view_shape(sem_.types, argument.type) &&
        !kernel_arguments(parameter, argument.type) && !batch) {
        c_.diagnostics.emit({Severity::Error,
                             "E0250",
                             "a '?Owned' payload holds owned values or Copyable read-only views",
                             node(where).span,
                             {{node(parameter.syntax).span, "declared '?Owned' here"}},
                             {"exclusive views, guards and callables cannot be stored in "
                              "containers; store an owned value or a read-only view"},
                             {}});
        return;
    }
    auto fail = [&](std::string contract, std::vector<std::string> notes = {},
                    std::vector<Label> labels = {}) {
        if (silence(holds_incomplete(argument.type))) {
            return;
        }
        if (contract == "Send" || contract == "Sync") {
            notes = {"declare the needed capability for opaque generic parameters",
                     "Shared, Weak, core.Array and text.String stay on one thread: use the sync "
                     "module's counterparts to cross threads; sync.Shared/sync.Weak need Send and "
                     "Sync payloads; Mutex needs Send; Kutu is never Sync"};
        }
        labels.insert(labels.begin(),
                      {node(parameter.syntax).span, "generic requirement declared here"});
        Diagnostic diagnostic{Severity::Error,
                              "E0250",
                              "'" + type_name(argument.type) + "' does not satisfy " + contract,
                              node(where).span,
                              std::move(labels),
                              {},
                              {}};
        if (contract == "Send" || contract == "Sync") {
            explain_capability(argument.type,
                               contract == "Send" ? cfg::Capability::Send : cfg::Capability::Sync,
                               diagnostic);
        }
        diagnostic.notes.insert(diagnostic.notes.end(), notes.begin(), notes.end());
        c_.diagnostics.emit(std::move(diagnostic));
    };
    if (!parameter.unsized && !sem_.types.sized(argument.type)) {
        fail("Sized; declare '?Sized' when only indirection is required");
    }
    if (thin && !thin_pointee(argument.type)) {
        fail("Thin (a sized type, Void or a C pointer-only record)",
             {"a raw pointer to a dynamic value would need its witness table; pass a Ref, MutRef "
              "or owner instead"});
        return;
    }
    if (!parameter.maybe_immovable && !sem_.types.movable(argument.type)) {
        auto protocol = conformance ? name(node(parameter.syntax).name) : std::string{};
        immovable_error(
            node(where).span,
            "'" + type_name(argument.type) + "' is immovable, but " +
                (conformance ? "protocol '" + protocol + "'" : "'" + name(parameter.name) + "'") +
                " requires Movable",
            argument.type,
            {conformance ? "declare 'protocol " + protocol +
                               ": ?Movable' when no requirement or default body "
                               "moves Self"
                         : "declare '" + name(parameter.name) +
                               ": ?Movable' where the declaration never moves its "
                               "values"},
            {}, {{node(parameter.syntax).span, "generic requirement declared here"}});
        return;
    }
    if (parameter.const_value && !sem_.types.const_value(argument.type)) {
        fail("ConstValue (copyable inline data without owners, references or destructors)");
        return;
    }
    if (parameter.atomic_integer && !sem_.types.atomic_integer(argument.type)) {
        fail("AtomicInteger (an integer type)");
        return;
    }
    if (parameter.integer_bits && !sem_.types.integer_bits(argument.type)) {
        fail("IntegerBits (an integer type, or a parameter bounded by core.Integer)");
        return;
    }
    if (parameter.floating_bits && !sem_.types.floating_bits(argument.type)) {
        fail("FloatingBits (a floating-point type, or a parameter bounded by core.Floating)");
        return;
    }
    if (parameter.atomic_value && !sem_.types.atomic_value(argument.type)) {
        fail("AtomicValue (an integer, Bool or raw pointer)");
        return;
    }
    if (parameter.any_bits_valid && !sem_.types.any_bits_valid(argument.type)) {
        fail("AnyBitsValid (every bit pattern is a value)");
        return;
    }
    if (parameter.zero_valid && !sem_.types.zero_valid(argument.type)) {
        fail("ZeroValid (all-zero bits are a value)");
        return;
    }
    if (parameter.bitwise_copyable && !sem_.types.bitwise_copyable(argument.type)) {
        fail("BitwiseCopyable");
    } else if (parameter.copyable && !sem_.types.copyable(argument.type)) {
        fail("Copyable");
    }
    if (!conformance && parameter.readonly_views &&
        !cfg::readonly_view_shape(sem_.types, argument.type)) {
        fail("readonly captured dependencies");
    }
    // A frame's capabilities depend on what its body holds across suspension.
    bool deferred = (parameter.send || parameter.sync) && sem_.types.pending_frame(argument.type);
    if (deferred) {
        pending_frame_obligations_.push_back(
            {argument.type, parameter.send, parameter.sync, where, parameter.syntax});
    }
    if (!deferred && parameter.send && !sem_.types.sendable(argument.type)) {
        fail("Send");
    }
    if (!deferred && parameter.sync && !sem_.types.shareable(argument.type)) {
        fail("Sync");
    }
    bool conforms = true;
    for (auto protocol : parameter.protocols) {
        // A generic body calls its handler's answers, checked once for every argument, so
        // it cannot await them.
        if (!parameter.evidence && async_answers(argument.type, protocol)) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0717",
                                 "'" + type_name(argument.type) + "' answers '" +
                                     sem_.protocols[protocol.value].name +
                                     "' by awaiting, which a generic parameter cannot take",
                                 node(where).span,
                                 {{node(parameter.syntax).span, "generic parameter declared here"}},
                                 {"provide this handler directly, inside an async function"},
                                 {}});
            conforms = false;
            continue;
        }
        if (parameter.evidence && handler_conforms(argument.type, protocol)) {
            continue;
        }
        if (!satisfies(argument.type, protocol)) {
            conforms = false;
            Diagnostic explanation;
            if (explain_condition(argument.type, protocol, explanation)) {
                fail("protocol '" + sem_.protocols[protocol.value].name + "'", explanation.notes,
                     explanation.labels);
            } else {
                fail("protocol '" + sem_.protocols[protocol.value].name + "'",
                     sem_.types.structural(argument.type)
                         ? structural_notes(argument.type, protocol)
                         : std::vector<std::string>{});
            }
        }
    }
    if (conforms &&
        !sem_.types.reflection_permissions(argument.type).contains(parameter.reflection)) {
        fail("the declared reflection permissions");
    }
}
std::vector<sem::Argument>
Collector::generic_arguments(const std::vector<sem::ParameterId>& parameters,
                             std::span<const NodeId> syntax, NodeId where) {
    if (parameters.size() != syntax.size()) {
        error(where, "E0250",
              "expected " + std::to_string(parameters.size()) +
                  " explicit generic arguments, found " + std::to_string(syntax.size()));
        return {};
    }
    std::vector<sem::Argument> arguments;
    for (size_t i = 0; i < parameters.size(); ++i) {
        auto parameter = sem_.types.parameter(parameters[i]);
        sem::Argument argument;
        if (node(syntax[i]).kind == NodeKind::InferredArgument) {
            error(syntax[i], "E0250",
                  "inference placeholders require a direct call with input arguments");
            return {};
        }
        if (parameter.size) {
            argument.size = parameter.boolean ? resolve_flag(syntax[i]) : resolve_size(syntax[i]);
        } else if (parameter.brand) {
            argument.type = resolve_brand(syntax[i]);
            if (!argument.type) {
                return {};
            }
        } else if (node(syntax[i]).kind != NodeKind::Type &&
                   node(syntax[i]).kind != NodeKind::TypeMember &&
                   node(syntax[i]).kind != NodeKind::DynamicType &&
                   node(syntax[i]).kind != NodeKind::OpaqueResult &&
                   node(syntax[i]).kind != NodeKind::Directive &&
                   node(syntax[i]).kind != NodeKind::Call) {
            error(syntax[i], "E0250", "this generic argument must be a type");
        } else {
            argument.type = resolve_type(syntax[i]);
        }
        check_constraints(parameters[i], argument, syntax[i]);
        arguments.push_back(argument);
    }
    check_callable_constraints(parameters, arguments, where);
    return arguments;
}
sem::TypeId Collector::self_application(sem::TypeId type) {
    if (!type) {
        return {};
    }
    std::vector<sem::Argument> arguments;
    for (auto id : sem_.types[type].parameters) {
        auto parameter = sem_.types.parameter(id);
        arguments.push_back(parameter.size ? sem::Argument{{}, sem::Size{0, id}}
                                           : sem::Argument{parameter.type, {}});
    }
    return sem_.types.apply(type, std::move(arguments));
}
sem::TypeId Collector::expression_type(NodeId expression, bool infer) {
    if (!expression) {
        return {};
    }
    auto spelling = type_spelling(expression);
    if (spelling.empty()) {
        return {};
    }
    auto arguments = c_.ast.children(node(expression).generics);
    bool missing =
        arguments.empty() || std::any_of(arguments.begin(), arguments.end(), [&](auto id) {
            return node(id).kind == NodeKind::InferredArgument;
        });
    if (infer && missing) {
        if (spelling == "Optional" || spelling == "Result") {
            std::vector<sem::ParameterId> parameters;
            std::vector<sem::TypeId> types;
            for (unsigned i = 0; i < (spelling == "Optional" ? 1u : 2u); ++i) {
                sem::GenericParameter parameter;
                parameter.syntax = expression;
                parameter.name = c_.atoms.intern(i ? "Error" : "Value");
                parameter.maybe_immovable = true;
                auto id = sem_.types.parameter(std::move(parameter), i ? "Error" : "Value");
                parameters.push_back(id);
                types.push_back(sem_.types.parameter(id).type);
            }
            auto type = spelling == "Optional" ? sem_.types.optional(types[0])
                                               : sem_.types.result(types[0], types[1]);
            builtin_call_parameters_[type.value] = std::move(parameters);
            return type;
        }
        if (auto type = named_type(spelling, expression);
            type && !sem_.types[type].parameters.empty()) {
            return type;
        }
    }
    if (!arguments.empty()) {
        return resolve_named_type(spelling, arguments, expression);
    }
    if (spelling == "Self" && self_type_) {
        return self_type_;
    }
    if (auto parameter = generic_parameter(c_.atoms.intern(spelling));
        parameter && !sem_.types.parameter(parameter).size) {
        return sem_.types.substitute(sem_.types.parameter(parameter).type,
                                     expansion_substitutions_);
    }
    bool alias = false;
    if (auto aliased = alias_type(spelling, arguments, expression, alias); alias) {
        return aliased;
    }
    auto type = named_type(spelling, expression);
    if (!type && node(expression).kind == NodeKind::Member) {
        auto base = expression_type(node(expression).base());
        if (base && !sem_.types.associated_members(base, node(expression).name).empty()) {
            return project_type(base, node(expression).name, expression);
        }
    }
    if (type && !sem_.types[type].parameters.empty()) {
        error(expression, "E0250", "generic type requires explicit arguments");
        return {};
    }
    return type;
}
void Collector::check_inline_types() {
    // Parameters are opaque owned payloads. Follow instantiated inline fields,
    // memoizing DAG nodes; repeated definitions with smaller arguments can be finite.
    std::vector<sem::TypeId> path;
    std::unordered_map<uint32_t, bool> memo;
    std::function<bool(sem::TypeId, unsigned)> finite = [&](sem::TypeId type, unsigned depth) {
        if (!type) {
            return continuing();
        }
        if (depth > 256) {
            return false;
        }
        auto metadata = sem_.types[type];
        auto identity = type;
        auto kind = metadata.kind;
        if (kind == sem::TypeKind::Pointer || kind == sem::TypeKind::Reference ||
            kind == sem::TypeKind::Owner || kind == sem::TypeKind::Span ||
            kind == sem::TypeKind::Guard || kind == sem::TypeKind::Parameter) {
            return true;
        }
        if (std::find(path.begin(), path.end(), identity) != path.end()) {
            return false;
        }
        if (auto found = memo.find(type.value); found != memo.end()) {
            return found->second;
        }
        path.push_back(identity);
        bool valid = true;
        if (kind == sem::TypeKind::Record || kind == sem::TypeKind::Tuple) {
            for (auto field : sem_.types.record(type).fields) {
                if (!finite(field.type, depth + 1)) {
                    valid = false;
                    break;
                }
            }
        } else if (kind == sem::TypeKind::Enum) {
            for (auto variant : sem_.types.enumeration(type).variants) {
                if (!finite(variant.payload, depth + 1)) {
                    valid = false;
                    break;
                }
            }
        } else if (kind == sem::TypeKind::ManualStorage) {
            valid = finite(sem_.types.manual_storage(type).element, depth + 1);
        } else if (kind == sem::TypeKind::Cell) {
            valid = finite(sem_.types.cell(type).element, depth + 1);
        } else if (kind == sem::TypeKind::Array) {
            valid = finite(sem_.types.array(type).element, depth + 1);
        }
        path.pop_back();
        memo[type.value] = valid;
        return valid;
    };
    for (auto [_, type] : type_names_) {
        if (!finite(type, 0)) {
            inline_cycle_ = true;
            error(sem_.types[type].declaration, "E0205",
                  "type has recursive inline storage or exceeds the type nesting limit");
        }
    }
}
} // namespace yugo::detail
