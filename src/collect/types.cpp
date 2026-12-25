#include "../integer_literal.h"
#include "collect.h"
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <limits>
#include <unordered_set>

namespace yugo::detail {
uint64_t Collector::magnitude(NodeId id, bool& valid) {
    if (auto found = synthesized_literals_.find(id.value); found != synthesized_literals_.end()) {
        valid = true;
        return found->second;
    }
    auto text = c_.sources.text(node(id).span);
    const auto radix = integer_radix(text);
    uint64_t value = 0;
    valid = text.size() > radix.prefix;
    // Lexing has validated separators. Check before multiplying, even at the u64 boundary.
    for (size_t i = radix.prefix; valid && i < text.size(); ++i) {
        if (text[i] == '_') {
            continue;
        }
        unsigned digit = integer_digit(text[i]);
        valid = digit < radix.base && value <= (UINT64_MAX - digit) / radix.base;
        if (valid) {
            value = value * radix.base + digit;
        }
    }
    if (!valid) {
        error(id, "E0204", "integer literal is not representable as a 64-bit magnitude");
    }
    return value;
}
sem::TypeId Collector::literal_type(NodeId id, sem::TypeId expected) {
    if (node(id).kind == NodeKind::Unary && node(id).op == TokenKind::Minus) {
        id = node(id).operand();
    }
    auto family = local_parameter(expected) ? numeric_family(expected) : NumericFamily{};
    if (node(id).kind == NodeKind::Integer) {
        return family.any() ||
                       (expected && (sem_.types.floating(expected) || sem_.types.integer(expected)))
                   ? expected
                   : sem_.types.named("Int");
    }
    if (node(id).kind == NodeKind::Floating) {
        return (expected && sem_.types.floating(expected)) || (family.floats && !family.integers)
                   ? expected
                   : builtin(mir::Builtin::F64);
    }
    return {};
}
sem::TypeId Collector::integer_literal(NodeId id, sem::TypeId expected, bool negative) {
    auto type = literal_type(id, expected);
    if (local_parameter(type)) {
        return generic_integer_literal(id, type, numeric_family(type), negative);
    }
    if (sem_.types.floating(type)) {
        return floating_integer_literal(id, type, negative);
    }
    auto scalar = sem_.types.numeric(type);
    bool valid;
    uint64_t value = magnitude(id, valid);
    uint64_t maximum = scalar.is_signed
                           ? (uint64_t{1} << (scalar.bits - 1)) - (negative ? 0 : 1)
                           : (scalar.bits == 64 ? UINT64_MAX : (uint64_t{1} << scalar.bits) - 1);
    if (valid && (value > maximum || (negative && !scalar.is_signed))) {
        error(id, "E0204", "integer literal is outside the range of '" + type_name(type) + "'");
    }
    info(id).integer = negative ? uint64_t{0} - value : value;
    info(id).constant = true;
    return info(id).type = type;
}
sem::TypeId Collector::resolve_binding_type(const Node& binding) {
    if (!binding.annotation()) {
        return {};
    }
    return resolve_type(binding.annotation(), binding.initializer());
}
sem::TypeId Collector::resolve_type(NodeId id, NodeId initializer, bool expand_optional) {
    auto type = resolve_type_impl(id, initializer, expand_optional);
    if (type && !sem_.types[type].origin.file) {
        sem_.types[type].origin = node(id).span;
    }
    if (type && headers_complete_) {
        check_type_storage(type, node(id).span);
    }
    auto result = sem_.types.substitute(type, expansion_substitutions_);
    if (result && id && function_ && group_program(function_)) {
        group_type_nodes_[id.value] = result;
    }
    return result;
}
sem::TypeId Collector::resolve_type_impl(NodeId id, NodeId initializer, bool expand_optional) {
    if (!id) {
        return builtin(mir::Builtin::Void);
    }
    const auto syntax = node(id);
    if (syntax.kind == NodeKind::Call) {
        auto value = evaluate_constant(id, sem_.types.type_value_type());
        return value ? c_.metaprogramming[value].type_value : sem::TypeId{};
    }
    if (syntax.kind == NodeKind::Directive) {
        auto result = directive(id);
        if (result && c_.metaprogramming.resolved.contains(id.value)) {
            auto value = c_.metaprogramming[c_.metaprogramming.resolved.at(id.value)];
            if (value.type_value) {
                return value.type_value;
            }
        }
        error(id, "E0351", "this query does not produce a type");
        return {};
    }
    if (name(syntax.name) == "type") {
        return sem_.types.type_value_type();
    }
    if (syntax.kind == NodeKind::Type || syntax.kind == NodeKind::Name) {
        meta::ConstantId constant;
        if (auto binding = constant_binding(syntax.name)) {
            if (auto found = c_.metaprogramming.resolved.find(binding.value);
                found != c_.metaprogramming.resolved.end()) {
                constant = found->second;
            } else {
                error(id, "E0351",
                      "a dependent constant cannot supply a type outside a static region");
                return {};
            }
        } else {
            constant = named_constant(name(syntax.name), id);
        }
        if (constant && c_.metaprogramming[constant].type_value) {
            return c_.metaprogramming[constant].type_value;
        }
    }
    if (syntax.kind == NodeKind::InferredArgument || name(syntax.name) == "_") {
        error(id, "E0250", "'_' is only supported as a generic argument at a call site");
        return {};
    }
    if ((syntax.marks & Optional) && expand_optional) {
        auto base = resolve_type(id, {}, false);
        if ((base == builtin(mir::Builtin::Void) || base == builtin(mir::Builtin::Never))) {
            error(id, "E0203", "Optional requires a storable type; use the empty tuple '()'");
            return {};
        }
        return base ? sem_.types.optional(base) : sem::TypeId{};
    }
    if (syntax.kind == NodeKind::TypeMember) {
        auto owner = resolve_type(syntax.projected_base());
        if (!owner) {
            return {};
        }
        auto definition = sem_.types[owner].definition ? sem_.types[owner].definition : owner;
        auto found = c_.metaprogramming.declarations.find(sem_.types[definition].name + "." +
                                                          name(syntax.name));
        if (found != c_.metaprogramming.declarations.end()) {
            auto value = member_constant(found->second, owner, id);
            if (value && c_.metaprogramming[value].type_value) {
                return c_.metaprogramming[value].type_value;
            }
            error(id, "E0351", "this member constant does not produce a concrete type");
            return {};
        }
        return project_type(owner, syntax.name, id);
    }
    if (syntax.kind == NodeKind::OpaqueResult) {
        error(id, "E0310", "'some' is only supported as the entire result of a function or method");
        return {};
    }
    if (syntax.kind == NodeKind::DynamicType) {
        return resolve_dynamic_type(id);
    }
    if (name(syntax.name) == "Function" && syntax.annotation()) {
        bool environment = callable_signature_;
        callable_signature_ = false; // Nested thin signatures cannot name this environment.
        sem::FunctionType signature;
        signature.unsafe = syntax.modifiers & Unsafe;
        signature.variadic = syntax.marks & CVariadic;
        if (syntax.modifiers & Stdcall) {
            if (c_.module.target.os != OperatingSystem::Windows || signature.variadic) {
                error(id, "E0212", "stdcall requires a nonvariadic Windows function type");
            }
            signature.stdcall = c_.module.target.architecture == Architecture::X86;
        }
        signature.result = resolve_type(syntax.annotation());
        std::unordered_map<uint32_t, uint32_t> names;
        for (auto parameter : c_.ast.children(id)) {
            auto input = node(parameter);
            if (input.kind == NodeKind::Parameter && name(input.name) == "self") {
                error(parameter, "E0260",
                      "'self' is reserved for the callable environment dependency");
            }
            auto type =
                resolve_type(input.kind == NodeKind::Parameter ? input.annotation() : parameter);
            if ((type == builtin(mir::Builtin::Void) || type == builtin(mir::Builtin::Never))) {
                error(parameter, "E0260",
                      "function pointer parameters cannot have type Void or Never");
            }
            if (input.kind == NodeKind::Parameter && input.name &&
                !names.emplace(input.name.value, signature.parameters.size()).second) {
                error(parameter, "E0260", "duplicate function signature parameter name");
            }
            signature.parameters.push_back(type);
            signature.conventions.push_back(input.modifiers & Inout ? mir::Convention::Inout
                                            : input.modifiers & Out ? mir::Convention::Out
                                            : input.modifiers & Borrowing
                                                ? mir::Convention::Borrowing
                                                : mir::Convention::Owned);
            if (signature.conventions.back() == mir::Convention::Owned && type &&
                !sem_.types.movable(type)) {
                immovable_input(parameter, type);
            }
        }
        if (syntax.effects()) {
            for (auto [effect, entry] : effect_list(syntax.effects(), &signature.row)) {
                (void)entry;
                signature.parameters.push_back(effect_object(effect));
                signature.conventions.push_back(sem_.protocols[effect.value].exclusive
                                                    ? mir::Convention::Inout
                                                    : mir::Convention::Borrowing);
                ++signature.evidence;
            }
        }
        if (syntax.marks & EmptyDependencies) {
            signature.borrow_contract.independent = true;
        } else if (labelled_dependencies(syntax.borrow_sources())) {
            // Aliases can freeze a function type before the general header pass.
            // Complete the result on demand instead of caching a missing contract.
            complete_type_headers(signature.result);
            auto environment_input = static_cast<uint32_t>(signature.parameters.size());
            std::vector<std::string> input_names(signature.parameters.size() + 1, "_");
            for (auto [atom, index] : names) {
                input_names[index] = name(Atom{atom});
            }
            input_names.back() = "self";
            DependencyInput input = [&](NodeId dependency) -> std::optional<cfg::BorrowSource> {
                if (name(node(dependency).name) == "self") {
                    if (node(dependency).dependency_path().count) {
                        error(dependency, "E0260",
                              "a callable environment dependency must name the whole self");
                        return std::nullopt;
                    }
                    return cfg::BorrowSource{environment_input};
                }
                auto found = names.find(node(dependency).name.value);
                if (found == names.end()) {
                    error(dependency, "E0260",
                          "a function signature dependency must name an input");
                    return std::nullopt;
                }
                return dependency_source(id, dependency, found->second,
                                         signature.parameters[found->second], "E0260");
            };
            auto contract = labelled_contract(id, signature.result, syntax.borrow_sources(), input,
                                              input_names, "E0260");
            if (contract.contains(environment_input)) {
                if (!contract.everywhere(environment_input)) {
                    error(id, "E0260", "'self' must be a dependency of every result component");
                }
                signature.borrows_environment = true;
                contract = contract.without_input(environment_input, false);
            }
            signature.borrow_contract = std::move(contract);
        } else {
            for (auto dependency : c_.ast.children(syntax.borrow_sources())) {
                auto found = names.find(node(dependency).name.value);
                if (name(node(dependency).name) == "self") {
                    if (node(dependency).dependency_path().count) {
                        error(dependency, "E0260",
                              "a callable environment dependency must name the whole self");
                    }
                    if (signature.borrows_environment) {
                        error(dependency, "E0260", "duplicate function signature dependency");
                    }
                    signature.borrows_environment = true;
                } else if (found == names.end()) {
                    error(dependency, "E0260",
                          "a function signature dependency must name an input");
                } else {
                    auto source = dependency_source(id, dependency, found->second,
                                                    signature.parameters[found->second], "E0260");
                    if (!source) {
                        continue;
                    }
                    if (signature.borrow_contract.contains(*source)) {
                        error(dependency, "E0260", "duplicate function signature dependency");
                    }
                    signature.borrow_contract.sources.push_back(*source);
                    std::sort(signature.borrow_contract.sources.begin(),
                              signature.borrow_contract.sources.end());
                }
            }
        }
        for (auto input : signature.borrow_contract.sources) {
            if (sem_.types.view_iterator(cfg::borrow_source_type(
                    sem_.types, signature.parameters[input.input], input))) {
                signature.borrow_contract.referent_sources.push_back(input);
            } else if (sem_.types.scoped_protocol_parameter(cfg::borrow_source_type(
                           sem_.types, signature.parameters[input.input], input))) {
                signature.borrow_contract.lending_sources.push_back(input);
            }
        }
        if (headers_complete_ &&
            sem_.types.scoped(signature.result) !=
                (signature.borrow_contract.declared() || signature.borrows_environment)) {
            error(id, "E0260", "a scoped function result requires explicit 'from' dependencies");
        }
        if (headers_complete_ &&
            !cfg::function_contract_valid(sem_.types, signature, environment)) {
            error(id, "E0260",
                  "invalid function signature: check parameter conventions, sized storage and "
                  "'from' dependencies");
        }
        if (signature.borrows_environment && !environment) {
            error(id, "E0260", "'from self' requires a callable contract, not a thin pointer");
        }
        callable_signature_ = environment;
        if (signature.variadic &&
            (!signature.unsafe || signature.evidence || !signature.borrow_contract.empty() ||
             std::any_of(signature.conventions.begin(), signature.conventions.end(),
                         [](auto mode) { return mode != mir::Convention::Owned; }))) {
            error(id, "E0806",
                  "a C variadic function pointer requires unsafe owned parameters and no effects "
                  "or borrow contract");
        }
        return sem_.types.function(std::move(signature));
    }
    if (syntax.modifiers & Unsafe) {
        error(id, "E0260", "unsafe in a type annotation requires a function pointer type");
    }
    if (syntax.marks & Grouped) {
        return resolve_type(syntax.grouped_type(), initializer);
    }
    if (name(syntax.name) == "FixedArray") {
        auto arguments = c_.ast.children(id);
        if (arguments.size() != 1 || !syntax.extent()) {
            error(id, "E0215", "a fixed array requires an element type and extent");
            return {};
        }
        auto element = resolve_type(arguments[0]);
        if ((element == builtin(mir::Builtin::Void) || element == builtin(mir::Builtin::Never))) {
            error(id, "E0203", "an array cannot store Void or Never");
            return {};
        }
        if (headers_complete_ && element && sem_.types.scoped(element) &&
            !cfg::descriptor_shape(sem_.types, element)) {
            error(id, "E0217",
                  "scoped arrays require view descriptors or Copyable metadata, without guards");
        }
        if (!element) {
            return {};
        }
        if (node(syntax.extent()).kind != NodeKind::InferredArgument) {
            return sem_.types.array(element, resolve_size(syntax.extent()));
        }
        if (initializer && node(initializer).kind == NodeKind::Array) {
            return sem_.types.array(element, c_.ast.children(initializer).size());
        }
        if (initializer && node(initializer).kind == NodeKind::ArrayRepeat) {
            auto count = resolve_size(node(initializer).extent());
            inferred_repeats_.insert(initializer.value);
            return sem_.types.array(element, count);
        }
        Diagnostic diagnostic{Severity::Error,
                              "E0215",
                              "cannot infer this array length",
                              node(syntax.extent()).span,
                              {},
                              {"write a length after ';' or use '[T;]' as the outer type of a "
                               "binding initialized with an array literal"},
                              {}};
        if (initializer) {
            diagnostic.labels.push_back({node(initializer).span, "expected an array literal here"});
        }
        c_.diagnostics.emit(std::move(diagnostic));
        return {};
    }
    return resolve_named_type(name(syntax.name), c_.ast.children(id), id);
}
sem::TypeId Collector::resolve_named_type(std::string spelling, std::span<const NodeId> arguments,
                                          NodeId id) {
    if (spelling == "Uninit" || spelling == "Manual") {
        if (arguments.size() != 1) {
            error(id, "E0281", spelling + " requires one owned, storable payload type");
            return {};
        }
        auto element = resolve_type(arguments[0]);
        if (!element) {
            return {};
        }
        // Uninit slots may hold Copyable read-only views for containers of views.
        if ((element == builtin(mir::Builtin::Void) || element == builtin(mir::Builtin::Never)) ||
            (headers_complete_ && sem_.types.scoped(element) &&
             (spelling == "Manual" || !cfg::heap_view_shape(sem_.types, element)))) {
            error(id, "E0281",
                  "manual storage cannot contain Void, Never or a scoped value (Uninit may hold "
                  "Copyable read-only views)");
            return {};
        }
        return sem_.types.manual_storage(element, spelling == "Manual");
    }
    if (spelling == "AtomicStorage" || spelling == "UnsafeCell") {
        bool atomic = spelling == "AtomicStorage";
        if (arguments.size() != 1) {
            error(id, "E0271", spelling + " requires one element type");
            return {};
        }
        auto element = resolve_type(arguments[0]);
        if (!element) {
            return {};
        }
        if (atomic && !sem_.types.atomic_value(element)) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0271",
                 "atomic storage requires an integer, Bool or raw pointer element",
                 node(arguments[0]).span,
                 {},
                 {"'" + sem_.types[element].name +
                  "' has no lock-free atomic representation; declare generic elements as "
                  "'T: AtomicValue', or protect other values with a lock"},
                 {}});
            return {};
        }
        if ((element == builtin(mir::Builtin::Void) || element == builtin(mir::Builtin::Never)) ||
            (headers_complete_ && sem_.types.scoped(element))) {
            error(id, "E0271", "cells require an owned, storable element type");
            return {};
        }
        return sem_.types.cell(element, atomic);
    }
    if (spelling == "Allocator" || spelling == "Arena") {
        if (!arguments.empty()) {
            error(id, "E0219", spelling + " does not take type arguments");
            return {};
        }
        return sem_.types.owner(spelling == "Allocator" ? sem::OwnerKind::Allocator
                                                        : sem::OwnerKind::Arena);
    }
    if (spelling == "GpuPending") {
        if (!arguments.empty()) {
            error(id, "E0219", "GpuPending does not take type arguments");
            return {};
        }
        return sem_.types.guard(sem::GuardKind::GpuPending, sem_.types.tuple({}));
    }
    if (spelling == "KutuReadGuard" || spelling == "KutuWriteGuard" || spelling == "MutexGuard" ||
        spelling == "ScopedThread") {
        if (arguments.size() != 1) {
            error(id, "E0219", "'" + spelling + "' requires one payload type");
            return {};
        }
        auto element = resolve_type(arguments[0]);
        if (!element) {
            return {};
        }
        if ((element == builtin(mir::Builtin::Void) || element == builtin(mir::Builtin::Never)) ||
            (headers_complete_ && sem_.types.scoped(element))) {
            error(id, "E0217", "guard payloads must be owned, storable types");
            return {};
        }
        auto kind = spelling == "KutuReadGuard"    ? sem::GuardKind::KutuRead
                    : spelling == "KutuWriteGuard" ? sem::GuardKind::KutuWrite
                    : spelling == "ScopedThread"   ? sem::GuardKind::ScopedThread
                                                   : sem::GuardKind::Mutex;
        return sem_.types.guard(kind, element);
    }
    if (spelling == "ReadSpan" || spelling == "WriteSpan") {
        if (arguments.size() != 1 && arguments.size() != 2) {
            error(id, "E0219",
                  "'" + spelling + "' requires one element type and an optional extent");
            return {};
        }
        sem::TypeId brand;
        if (arguments.size() == 2 && !(brand = resolve_brand(arguments[1]))) {
            return {};
        }
        auto element = resolve_type(arguments[0]);
        if (!element) {
            return {};
        }
        if ((element == builtin(mir::Builtin::Void) || element == builtin(mir::Builtin::Never)) ||
            (headers_complete_ && sem_.types.scoped(element) &&
             !cfg::addressable_views(sem_.types, element))) {
            error(id, "E0217", "span elements must be owned values, views or aggregates of views");
            return {};
        }
        return sem_.types.span(element, spelling == "WriteSpan", brand);
    }
    // `sync.Shared` and `sync.Weak` are the source names of the atomic owners. They are
    // resolved here, not declared as aliases, so they take the same payloads as `Shared`.
    if (auto dot = spelling.rfind('.'); dot != std::string::npos) {
        auto member = std::string_view(spelling).substr(dot + 1);
        if (member == "Shared" || member == "Weak") {
            auto qualifier = std::string_view(spelling).substr(0, dot);
            for (auto import : c_.file_scopes.at(node(id).span.file.value).imports) {
                if (c_.atoms.get(import.qualifier) == qualifier &&
                    c_.source_modules[import.target.value].name == "sync") {
                    spelling = member == "Shared" ? "AtomicShared" : "AtomicWeak";
                    break;
                }
            }
        }
    }
    if (spelling == "Shared" || spelling == "Unique" || spelling == "Weak" ||
        spelling == "Storage" || spelling == "Kutu" || spelling == "Mutex" ||
        spelling == "Thread" || spelling == "AtomicShared" || spelling == "AtomicWeak") {
        if (arguments.size() != 1) {
            error(id, "E0219",
                  "'" +
                      std::string(spelling == "AtomicShared" ? "sync.Shared"
                                  : spelling == "AtomicWeak" ? "sync.Weak"
                                                             : spelling) +
                      "' requires one payload type");
            return {};
        }
        auto payload = resolve_type(arguments[0]);
        if (!payload) {
            return {};
        }
        bool views = spelling == "Shared" || spelling == "Unique" || spelling == "Storage" ||
                     spelling == "AtomicShared";
        if ((payload == builtin(mir::Builtin::Void) || payload == builtin(mir::Builtin::Never)) ||
            (headers_complete_ && sem_.types.scoped(payload) &&
             (!views || !cfg::heap_view_shape(sem_.types, payload)))) {
            error(id, "E0270",
                  views ? "heap owners hold owned values or Copyable read-only views"
                        : "heap owners require an owned, storable payload type");
            return {};
        }
        auto kind = spelling == "Shared"         ? sem::OwnerKind::Shared
                    : spelling == "AtomicShared" ? sem::OwnerKind::AtomicShared
                    : spelling == "AtomicWeak"   ? sem::OwnerKind::AtomicWeak
                    : spelling == "Unique"       ? sem::OwnerKind::Unique
                    : spelling == "Weak"         ? sem::OwnerKind::Weak
                    : spelling == "Storage"      ? sem::OwnerKind::Storage
                    : spelling == "Kutu"         ? sem::OwnerKind::Kutu
                    : spelling == "Mutex"        ? sem::OwnerKind::Mutex
                                                 : sem::OwnerKind::Thread;
        return sem_.types.owner(kind, payload);
    }
    if (spelling == "Tuple" || spelling == "Optional" || spelling == "Result") {
        std::vector<sem::TypeId> elements;
        for (auto argument : arguments) {
            auto element = resolve_type(argument);
            if (!element) {
                return {};
            }
            if ((element == builtin(mir::Builtin::Void) ||
                 element == builtin(mir::Builtin::Never))) {
                error(argument, "E0203",
                      "stored values cannot have type Void or Never; use the empty tuple '()'");
                return {};
            }
            elements.push_back(element);
        }
        if (spelling == "Tuple") {
            return sem_.types.tuple(elements);
        }
        if (elements.size() != (spelling == "Optional" ? 1u : 2u)) {
            error(id, "E0219", "wrong number of type arguments for '" + spelling + "'");
            return {};
        }
        return spelling == "Optional" ? sem_.types.optional(elements[0])
                                      : sem_.types.result(elements[0], elements[1]);
    }
    if (spelling == "UnsafePointer" || spelling == "UnsafeMutablePointer" ||
        spelling == "CVolatilePointer" || spelling == "CVolatileMutablePointer" ||
        spelling == "Ref" || spelling == "MutRef" || spelling == "Local") {
        if (arguments.size() != 1) {
            error(id, "E0219", "'" + spelling + "' requires one element type");
            return {};
        }
        auto element = resolve_type(arguments[0]);
        if (!element) {
            return {};
        }
        if (element == builtin(mir::Builtin::Never)) {
            error(id, "E0203", "Never is supported only as a function result type");
            return {};
        }
        // A Local's payload lives in region memory, which may hold any scoped value.
        if (headers_complete_ && (spelling == "Ref" || spelling == "MutRef") &&
            sem_.types.scoped(element) && !sem_.types.callable(element) &&
            !cfg::scoped_owner(sem_.types, element) &&
            !cfg::addressable_views(sem_.types, element)) {
            error(id, "E0217",
                  "references to scoped values require views or aggregates of views without "
                  "guards");
        }
        bool owning = spelling == "Local";
        return sem_.types.pointer(
            element,
            spelling == "UnsafeMutablePointer" || spelling == "MutRef" ||
                spelling == "CVolatileMutablePointer" || owning,
            spelling == "Ref" || spelling == "MutRef" || owning,
            spelling == "CVolatilePointer" || spelling == "CVolatileMutablePointer", owning);
    }
    auto nested =
        spelling.find('.') != std::string::npos ? nested_type(spelling, id) : sem::TypeId{};
    if (auto dot = spelling.find('.'); dot != std::string::npos && !nested) {
        auto prefix = spelling.substr(0, dot);
        sem::TypeId base;
        if (prefix == "Self") {
            base = self_type_;
        } else if (auto parameter = generic_parameter(c_.atoms.intern(prefix));
                   parameter && !sem_.types.parameter(parameter).size) {
            base = sem_.types.parameter(parameter).type;
        } else {
            // Module-qualified nominal names take precedence over member selection.
            for (auto end = spelling.rfind('.'); end != std::string::npos;
                 end = end ? spelling.rfind('.', end - 1) : std::string::npos) {
                base = named_type(spelling.substr(0, end), id);
                if (base) {
                    dot = end;
                    break;
                }
            }
        }
        if (base) {
            if (!arguments.empty()) {
                error(id, "E0253", "associated types do not take generic arguments");
                return {};
            }
            while (dot != std::string::npos) {
                auto end = spelling.find('.', dot + 1);
                base = project_type(base, c_.atoms.intern(spelling.substr(dot + 1, end - dot - 1)),
                                    id);
                dot = end;
            }
            return base;
        }
    }
    sem::TypeId type = nested;
    if (spelling == "Self") {
        type = self_type_;
    }
    if (auto parameter = generic_parameter(c_.atoms.intern(spelling));
        parameter && !sem_.types.parameter(parameter).size) {
        if (sem_.types.parameter(parameter).brand) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0292",
                 "'" + spelling + "' is an extent; it has no values of its own",
                 node(id).span,
                 {},
                 {"an extent brands spans and indices: 'ReadSpan<T, " + spelling +
                  ">', 'core.Index<" + spelling + ">', 'core.Extent<" + spelling + ">'"},
                 {}});
            return {};
        }
        if (sem_.types.parameter(parameter).effect_row) {
            error(id, "E0712",
                  "'" + spelling + "' is an effect variable; name it only in 'uses' clauses");
            return {};
        }
        type = sem_.types.parameter(parameter).type;
    }
    if (!type) {
        bool alias = false;
        auto aliased = alias_type(spelling, arguments, id, alias);
        if (alias) {
            return aliased;
        }
        type = named_type(spelling, id);
    }
    if (!type) {
        type = primary_projection(spelling, id);
    }
    if (!type) {
        unknown_type(spelling, id);
        return {};
    }
    auto parameters = sem_.types[type].parameters;
    if (arguments.empty() && parameters.empty()) {
        return type;
    }
    auto actual = generic_arguments(parameters, arguments, id);
    if (actual.size() != parameters.size()) {
        return {};
    }
    auto applied = sem_.types.apply(type, std::move(actual));
    if (headers_complete_) {
        check_where_constraints(sem_.types[type].constraints, sem_.types.environment(applied), id);
        check_applied_sizes(applied, id);
    } else if (!sem_.types.symbolic(applied) && pending_sizes_.size() < 65536) {
        pending_sizes_.push_back({applied, id});
    }
    return applied;
}
bool Collector::check_applied_sizes(sem::TypeId applied, NodeId use) {
    if (sem_.types.symbolic(applied)) {
        return true;
    }
    const auto kind = sem_.types[applied].kind;
    if (kind == sem::TypeKind::Record) {
        (void)sem_.types.record(applied);
    } else if (kind == sem::TypeKind::Enum) {
        (void)sem_.types.enumeration(applied);
    }
    if (!sem_.types.invalid_sizes()) {
        return true;
    }
    auto report = [&](const std::string& problem, const std::string& part, SourceSpan at) {
        c_.diagnostics.emit({Severity::Error,
                             "E0215",
                             "'" + type_name(applied) + "' has an invalid size: " + problem,
                             node(use).span,
                             {{at, part + " computes its size from the generic arguments"}},
                             {"choose generic arguments for which every size is a nonnegative Int"},
                             {}});
        return false;
    };
    if (kind == sem::TypeKind::Record) {
        const auto fields = sem_.types.record(applied).fields;
        for (const auto& field : fields) {
            if (auto problem = sem_.types.invalid_size(field.type); !problem.empty()) {
                return report(problem, "field '" + field.name + "'", field.span);
            }
        }
    } else if (kind == sem::TypeKind::Enum) {
        const auto variants = sem_.types.enumeration(applied).variants;
        for (const auto& variant : variants) {
            if (auto problem = sem_.types.invalid_size(variant.payload); !problem.empty()) {
                return report(problem, "case '" + variant.name + "'", variant.span);
            }
        }
    }
    return true;
}
sem::TypeId Collector::resolve_brand(NodeId id) {
    auto syntax = node(id);
    if (syntax.kind == NodeKind::Type && syntax.name && c_.ast.children(id).empty() &&
        !(syntax.marks & Optional)) {
        if (auto parameter = generic_parameter(syntax.name);
            parameter && sem_.types.parameter(parameter).brand) {
            return sem_.types.parameter(parameter).type;
        }
    }
    c_.diagnostics.emit({Severity::Error,
                         "E0292",
                         "expected the name of an extent",
                         syntax.span,
                         {},
                         {"extents are named by an extent block ('extent n of (a, b) { ... }') "
                          "or an 'extent B' generic parameter"},
                         {}});
    return {};
}
sem::TypeId Collector::primary_projection(const std::string& spelling, NodeId id) {
    if (!self_type_) {
        return {};
    }
    for (uint32_t p = 1; p < sem_.protocols.size(); ++p) {
        const auto& protocol = sem_.protocols[p];
        if (protocol.self != self_type_) {
            continue;
        }
        for (auto atom : protocol.primary) {
            if (name(atom) == spelling) {
                return project_type(self_type_, atom, id);
            }
        }
    }
    return {};
}
} // namespace yugo::detail
