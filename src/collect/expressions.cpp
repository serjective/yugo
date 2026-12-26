#include "collect.h"
#include "yugo/cfg/scalar.h"
#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdlib>
#include <limits>
#include <unordered_set>

namespace yugo::detail {
void Collector::require_owned(NodeId id) {
    if (!id || !info(id).type || info(id).no_completion) {
        return;
    }
    c_value_access(id);
    if (!constant_context_ && meta::compile_only(sem_.types, info(id).type)) {
        error(id, "E0351", "compile-time type metadata cannot escape into a runtime value");
        return;
    }
    if (!sem_.types.sized(info(id).type)) {
        error(id, "E0257",
              "an unsized payload cannot be copied, moved or stored by value; borrow it");
        return;
    }
    if (info(id).place && !sem_.types.copyable(info(id).type) &&
        !silence(holds_incomplete(info(id).type))) {
        auto root = id;
        while (info(root).resolution != sem::Resolution::Global &&
               (node(root).kind == NodeKind::Member || node(root).kind == NodeKind::Index) &&
               node(root).base()) {
            root = node(root).base();
        }
        bool global = info(root).resolution == sem::Resolution::Global;
        Diagnostic diagnostic{
            Severity::Error,
            "E0220",
            "'" + type_name(info(id).type) + "' cannot be copied",
            node(id).span,
            {},
            {global ? "pass this global to a borrowing parameter; globals cannot be consumed"
                    : "transfer an entire owned binding with 'consume', or pass it to a borrowing "
                      "parameter"},
            {}};
        if (iteration_copies_.contains(id.value)) {
            diagnostic.notes = {
                "plain iteration requires Copyable elements; use 'borrow' to inspect "
                "elements by reference, or 'consume' to move from an owned source"};
        }
        if (!sem_.types.movable(info(id).type)) {
            diagnostic.notes = {"an immovable value is never copied or moved; pass it to a "
                                "borrowing, inout or out parameter"};
            if (auto origin = immovable_origin(info(id).type)) {
                diagnostic.labels.push_back(std::move(*origin));
            }
        }
        if (global) {
            diagnostic.labels.push_back(
                {sem_.globals[info(root).target].span, "global storage is declared here"});
        }
        auto metadata = sem_.types[info(id).type];
        if (metadata.kind == sem::TypeKind::Parameter) {
            auto parameter = sem_.types.parameter(std::get<sem::ParameterId>(metadata.data));
            diagnostic.labels.push_back(
                {node(parameter.syntax).span, "this parameter does not require Copyable"});
            diagnostic.notes.push_back("if copying is part of this function's contract, declare '" +
                                       type_name(info(id).type) + ": Copyable'");
        }
        c_.diagnostics.emit(std::move(diagnostic));
        return;
    }
    // A noncopyable field or array element of a computed value would be a partial move
    // out of a temporary; lowering only borrows such parts in place (computed_place).
    auto part = [&](NodeId part) {
        return (node(part).kind == NodeKind::Member &&
                info(part).resolution == sem::Resolution::Field) ||
               (node(part).kind == NodeKind::Index &&
                info(part).resolution == sem::Resolution::None);
    };
    if (!info(id).place && part(id) && !sem_.types.copyable(info(id).type)) {
        auto root = node(id).base();
        while (part(root) && !info(root).place) {
            root = node(root).base();
        }
        Diagnostic diagnostic{Severity::Error,
                              "E0220",
                              "'" + type_name(info(id).type) +
                                  "' cannot be moved out of a temporary value; partial field "
                                  "moves are not supported",
                              node(id).span,
                              {{node(root).span, "this temporary owns it"}},
                              {"borrow it where it is (a read-only method call or a borrowing "
                               "argument), or bind the whole value first"},
                              {}};
        if (sem_.types[info(id).type].kind == sem::TypeKind::Parameter) {
            diagnostic.notes.push_back("if copying is part of this function's contract, declare '" +
                                       type_name(info(id).type) + ": Copyable'");
        }
        c_.diagnostics.emit(std::move(diagnostic));
    }
}
void Collector::require_owned_binding(NodeId id) {
    if (info(id).resolution == sem::Resolution::Global) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0220",
             "global variables cannot be consumed or dropped",
             node(id).span,
             {{sem_.globals[info(id).target].span, "process-owned storage is declared here"}},
             {"borrow the value instead; Copyable globals can also be copied"},
             {}});
    } else if (node(id).kind != NodeKind::Name || info(id).resolution != sem::Resolution::Local) {
        if (silence(!info(id).type)) {
            return;
        }
        auto kind = node(id).kind;
        error(id, "E0220",
              kind == NodeKind::Member || kind == NodeKind::Index
                  ? "ownership transfer requires an entire named binding; partial field moves "
                    "are not supported"
                  : "ownership transfer names a binding; a computed value is already moved "
                    "where it is used");
    } else {
        const auto& binding = sem_.functions[function_.value].locals[info(id).target];
        if (binding.convention == mir::Convention::Out) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0847",
                                 "an out parameter cannot be consumed or dropped",
                                 node(id).span,
                                 {{binding.span, "out parameter declared here"}},
                                 {"the callee fills out storage for its caller; borrow it once "
                                  "every field holds a value"},
                                 {}});
        } else if (binding.convention != mir::Convention::Owned) {
            error(id, "E0220", "cannot consume or drop a borrowed parameter");
        }
    }
}
sem::TypeId Collector::enum_base(NodeId member, sem::TypeId expected, bool infer) {
    auto syntax = node(member);
    if (!syntax.base()) {
        auto type = expected;
        return type && sem_.types[type].kind == sem::TypeKind::Enum ? type : sem::TypeId{};
    }
    auto root = syntax.base();
    while (node(root).kind == NodeKind::Member && node(root).base()) {
        root = node(root).base();
    }
    if (node(root).kind == NodeKind::Name && value_binding(node(root).name)) {
        return {};
    }
    if (!enclosing_.empty() && nested_type(type_spelling(member), member, false)) {
        return {};
    }
    auto type = expression_type(syntax.base(), infer);
    if (type && sem_.types[type].kind == sem::TypeKind::Enum) {
        auto definition = sem_.types[type].definition ? sem_.types[type].definition : type;
        if (methods_.contains(type_name(definition) + "." + name(syntax.name)) ||
            protocol_method(type, syntax.name, member)) {
            return {};
        }
        return type;
    }
    return {};
}
sem::TypeId Collector::construct_variant(NodeId id, NodeId member, sem::TypeId type,
                                         std::span<const NodeId> arguments) {
    if (auto declaration = sem_.types[type].declaration) {
        visible(declaration, id);
    }
    complete_type_headers(type);
    const auto& variants = sem_.types.enumeration(type).variants;
    const auto case_name = name(node(member).name);
    for (uint32_t tag = 0; tag < variants.size(); ++tag) {
        if (variants[tag].name != case_name) {
            continue;
        }
        // Argument checking can expand types; keep only the selected case's metadata.
        const auto variant = variants[tag];
        auto fields = sem_.types.record(variant.payload).fields;
        if (arguments.size() != fields.size()) {
            error(id, "E0207",
                  "case '" + variant.name + "' expects " + std::to_string(fields.size()) +
                      " payload values");
            return {};
        }
        for (size_t i = 0; i < arguments.size(); ++i) {
            auto argument = node(arguments[i]);
            auto expected_label =
                variant.payload_labels.empty() ? std::string{} : variant.payload_labels[i];
            if (name(argument.name) != expected_label) {
                Diagnostic diagnostic{
                    Severity::Error,
                    "E0207",
                    expected_label.empty() ? "this enum payload is unlabeled"
                                           : "expected payload label '" + expected_label + "'",
                    argument.span,
                    {{expected_label.empty() ? variant.span : variant.payload_label_spans[i],
                      expected_label.empty() ? "enum case declared here"
                                             : "payload label declared here"}},
                    {},
                    {}};
                if (!argument.name && !expected_label.empty()) {
                    auto insertion = node(argument.operand()).span;
                    insertion.end = insertion.begin;
                    diagnostic.fixes.push_back({insertion, expected_label + ": ", true});
                }
                c_.diagnostics.emit(std::move(diagnostic));
            }
            auto expected = fields[i].type;
            mismatch(argument.operand(), expected, expression(argument.operand(), expected));
            require_owned(argument.operand());
        }
        info(id).resolution = sem::Resolution::Variant;
        info(id).target = tag;
        return info(id).type = type;
    }
    error(member, "E0201",
          "'" + sem_.types[type].name + "' has no case '" + name(node(member).name) + "'");
    return {};
}
sem::TypeId Collector::pointer_place(NodeId id, sem::TypeId type) {
    auto pointer = sem_.types.pointer(type);
    if (sem_.types[pointer.element].kind == sem::TypeKind::Record &&
        sem_.types.record(pointer.element).c_layout.opaque) {
        error(id, "E0803", "an opaque C handle has no accessible pointee value");
        return {};
    }
    if (pointer.element == builtin(mir::Builtin::Void)) {
        error(id, "E0203", "a pointer to Void has no accessible pointee value");
        return {};
    }
    if (sem_.types[type].kind == sem::TypeKind::Pointer) {
        require_unsafe(id);
    }
    info(id).place = true;
    info(id).writable = pointer.writable;
    auto root = node(id).kind == NodeKind::Unary ? node(id).operand() : node(id).base();
    if (read_only_capture(root)) {
        info(id).writable = false;
    }
    info(id).resolution = sem::Resolution::Pointer;
    return info(id).type = pointer.element;
}
sem::TypeId Collector::payload_place(NodeId id, NodeId base, sem::TypeId type) {
    if (sem_.types[type].kind == sem::TypeKind::Guard &&
        sem_.types.guard(type).kind == sem::GuardKind::ScopedThread) {
        error(id, "E0272",
              "a scoped thread handle has no payload; join it to receive the worker's result");
        return {};
    }
    if (sem_.types[type].kind == sem::TypeKind::Guard &&
        sem_.types.guard(type).kind == sem::GuardKind::GpuPending) {
        error(id, "E0272", "a pending GPU submission has no payload; wait for it");
        return {};
    }
    if (sem_.types[type].kind == sem::TypeKind::Guard) {
        auto guard = sem_.types.guard(type);
        info(id).resolution = sem::Resolution::GuardPayload;
        info(id).place = true;
        bool borrowed_guard =
            node(base).kind == NodeKind::Name && info(base).resolution == sem::Resolution::Local &&
            sem_.functions[function_.value].locals[info(base).target].convention !=
                mir::Convention::Owned;
        borrowed_guard |= read_only_capture(base);
        info(id).writable = guard.kind != sem::GuardKind::KutuRead && !borrowed_guard;
        return info(id).type = guard.element;
    }
    if (sem_.types[type].kind == sem::TypeKind::Owner) {
        auto owner = sem_.types.owner(type);
        if (cfg::shared_family(owner.kind) || owner.kind == sem::OwnerKind::Unique) {
            info(id).resolution = sem::Resolution::OwnerPayload;
            info(id).place = true;
            info(id).writable = owner.kind == sem::OwnerKind::Unique && info(base).writable;
            return info(id).type = owner.element;
        }
    }
    if (sem_.types[type].kind == sem::TypeKind::Pointer ||
        sem_.types[type].kind == sem::TypeKind::Reference) {
        return pointer_place(id, type);
    }
    error(id, "E0203", "this type has no dereferenceable payload");
    return {};
}
sem::TypeId Collector::member(NodeId id, sem::TypeId expected) {
    const auto syntax = node(id);
    if (auto alias = path_alias(id)) {
        auto& binding = sem_.functions[function_.value].locals[alias];
        binding.used = true;
        info(id).resolution = sem::Resolution::Local;
        info(id).target = alias;
        info(id).place = true;
        info(id).writable = binding.mutable_local;
        return info(id).type = binding.type;
    }
    if (syntax.marks & Reflected) {
        auto builder = builder_binding(syntax.base());
        auto base = builder ? c_.metaprogramming.builders.at(builder.value).type
                            : expression(syntax.base());
        if (!base) {
            return {};
        }
        auto kind = sem_.types[base].kind;
        if ((kind != sem::TypeKind::Record && kind != sem::TypeKind::Tuple) ||
            sem_.types.record(base).closure || base == builtin(mir::Builtin::Bytes)) {
            error(id, "E0353", "#field requires an accessible struct or tuple");
            return {};
        }
        if (sem_.types.record(base).union_layout) {
            require_unsafe(id);
        }
        auto index = evaluate_constant(syntax.rhs());
        if (!index) {
            return {};
        }
        const auto& selector = c_.metaprogramming[index];
        auto slot = selector.integer;
        if (selector.type != sem_.types.named("Int")) {
            if (!check_descriptor(selector, syntax.rhs())) {
                return {};
            }
            if (sem_.types.record(selector.type).metadata != sem::MetadataKind::Field ||
                selector.declaration_owner != base) {
                error(id, "E0353",
                      "#field descriptor must describe a field of this exact owner type");
                return {};
            }
            slot = selector.member_index;
        }
        const auto fields = sem_.types.record(base).fields;
        if (slot >= fields.size()) {
            error(id, "E0353", "field index is out of bounds");
            return {};
        }
        if (builder) {
            auto local = c_.metaprogramming.builders.at(builder.value).fields[slot];
            c_.metaprogramming.builder_uses[id.value] = builder;
            info(id).resolution = sem::Resolution::BuilderField;
            info(id).target = local.value;
            info(id).place = true;
            info(id).writable = fields[slot].mutable_field;
            return info(id).type = fields[slot].type;
        }
        reflection_access(base, static_cast<uint32_t>(slot), id);
        info(id).resolution = sem::Resolution::Field;
        info(id).target = static_cast<uint32_t>(slot);
        info(id).place = info(syntax.base()).place;
        info(id).writable =
            info(syntax.base()).writable && fields[slot].mutable_field &&
            reflection_access(base, static_cast<uint32_t>(slot), id, true, false, false);
        if (auto constant = c_.metaprogramming.resolved.find(syntax.base().value);
            constant != c_.metaprogramming.resolved.end()) {
            c_.metaprogramming.resolved[id.value] =
                c_.metaprogramming[constant->second].elements.at(slot);
            info(id).place = info(id).writable = false;
        }
        return info(id).type = fields[slot].type;
    }
    if (!syntax.name) {
        incomplete_member(id);
        return {};
    }
    if (auto global = global_reference(id)) {
        return global;
    }
    if (auto enumeration = enum_base(id, expected)) {
        return construct_variant(id, id, enumeration, {});
    }
    if (auto function = function_value(id)) {
        return function;
    }
    if (!syntax.base()) {
        error(id, "E0201", "a contextual member needs an enum type");
        return {};
    }
    auto base = expression(syntax.base());
    if (!base) {
        return {};
    }
    auto type = base;
    complete_type_headers(type);
    if (sem_.types[type].kind == sem::TypeKind::Span && name(syntax.name) == "count") {
        info(id).resolution = sem::Resolution::SpanCount;
        return info(id).type = sem_.types.named("Int");
    }
    if (sem_.types[type].kind == sem::TypeKind::Span && name(syntax.name) == "extent" &&
        sem_.types.brand(sem_.types.span(type).brand)) {
        resolve_extent_definitions();
        info(id).resolution = sem::Resolution::ExtentMake;
        sem_.extent_makes[id.value] = false;
        return info(id).type = sem_.types.apply(sem_.extent_definition,
                                                {sem::Argument{sem_.types.span(type).brand, {}}});
    }
    if (name(syntax.name) == "pointee" &&
        (sem_.types[type].kind == sem::TypeKind::Guard ||
         (sem_.types[type].kind == sem::TypeKind::Owner &&
          (cfg::shared_family(sem_.types.owner(type).kind) ||
           sem_.types.owner(type).kind == sem::OwnerKind::Unique)) ||
         sem_.types[type].kind == sem::TypeKind::Pointer ||
         sem_.types[type].kind == sem::TypeKind::Reference)) {
        return payload_place(id, syntax.base(), type);
    }
    if (sem_.types[type].kind == sem::TypeKind::Record ||
        sem_.types[type].kind == sem::TypeKind::Tuple) {
        if (sem_.types.record(type).closure) {
            error(id, "E0261",
                  "closure captures are accessible only by their bindings inside the body");
            return {};
        }
        if (sem_.types.record(type).union_layout) {
            require_unsafe(id);
        }
        const auto& fields = sem_.types.record(type).fields;
        for (uint32_t i = 0; i < fields.size(); ++i) {
            if (fields[i].name == name(syntax.name)) {
                if (sem_.types.record(type).column_view && !sem_.types[type].arguments.empty()) {
                    check_field_access(sem_.types[type].arguments[0].type, i, id);
                } else {
                    check_field_access(base, i, id);
                }
                info(id).resolution = sem::Resolution::Field;
                info(id).target = i;
                info(id).place = info(syntax.base()).place;
                info(id).writable = info(syntax.base()).writable && fields[i].mutable_field;
                if (info(syntax.base()).resolution == sem::Resolution::ColumnRow) {
                    column_field(id, syntax.base());
                }
                if (auto constant = c_.metaprogramming.resolved.find(syntax.base().value);
                    constant != c_.metaprogramming.resolved.end()) {
                    c_.metaprogramming.resolved[id.value] =
                        c_.metaprogramming[constant->second].elements.at(i);
                    info(id).place = info(id).writable = false;
                }
                silence(!fields[i].type);
                return info(id).type = fields[i].type;
            }
        }
        if (auto lanes = swizzle(id, type)) {
            return info(id).type = *lanes;
        }
    }
    if (silence(incomplete(base))) {
        return {};
    }
    // A generator that uses a suspending effect has no next(): only a `for` loop's step
    // answers its requests (check_iteration).
    auto generator = frame_function(base);
    if (generator && sem_.functions[generator.value].generator &&
        sem_.functions[generator.value].requesting) {
        const auto& function = sem_.functions[generator.value];
        c_.diagnostics.emit({Severity::Error,
                             "E0717",
                             "'" + name(function.name) + "' uses the suspending effect '" +
                                 sem_.protocols[function.requests.value].name +
                                 "'; iterate it with a 'for' loop",
                             syntax.span,
                             {},
                             {"each step of the loop answers or forwards its requests"},
                             {}});
        return {};
    }
    error(id, "E0201", "'" + type_name(base) + "' has no field '" + name(syntax.name) + "'");
    return {};
}
void Collector::incomplete_member(NodeId member) {
    silence(true);
    auto base = node(member).base();
    if (!base) {
        return;
    }
    const auto& syntax = node(base);
    if (syntax.kind == NodeKind::Name && !value_binding(syntax.name) &&
        !named_global(name(syntax.name), base)) {
        if (auto type = expression_type(base)) {
            info(base).type = type;
        }
        return;
    }
    expression(base);
}
sem::TypeId Collector::call(NodeId id, sem::TypeId expected) {
    auto syntax = node(id);
    if (auto hidden = extent_hidden_.find(id.value); hidden != extent_hidden_.end()) {
        if (hidden->second.make || hidden->second.index) {
            return extent_make(id);
        }
        return extent_view(id, {}, hidden->second.brand, hidden->second.writable);
    }
    auto callee = node(syntax.callee());
    auto argument_span = c_.ast.children(id);
    std::vector<NodeId> arguments(argument_span.begin(), argument_span.end());
    if (callee.kind == NodeKind::Member && !callee.name && !(callee.marks & Reflected)) {
        incomplete_member(syntax.callee());
        for (auto argument : arguments) {
            expression(node(argument).operand());
        }
        return {};
    }
    if (callee.kind == NodeKind::Member) {
        auto owner = expression_type(callee.base(), true);
        auto constant =
            owner ? select_constant(owner, callee.name, syntax.callee(), false) : NodeId{};
        if (constant && !meta::compile_only(sem_.types, check_constant_member(constant))) {
            std::vector<FixIt> fixes;
            auto span = syntax.span;
            span.begin = callee.span.end;
            if (arguments.empty() && c_.sources.text(span) == "()") {
                fixes.push_back({span, "", true});
            }
            c_.diagnostics.emit({Severity::Error,
                                 "E0253",
                                 "associated constant '" + name(callee.name) +
                                     "' is a value; remove the call parentheses",
                                 syntax.span,
                                 {},
                                 {},
                                 std::move(fixes)});
            return {};
        }
        if (auto enumeration = enum_base(syntax.callee(), expected, true)) {
            enumeration = infer_construction(enumeration, callee.base(), arguments, callee.name);
            return enumeration ? construct_variant(id, syntax.callee(), enumeration, arguments)
                               : sem::TypeId{};
        }
    }
    const bool adapter = callee.kind == NodeKind::Member && iteration_method(name(callee.name));
    // Apply iteration modes before taking a reference so named WriteSpans can be
    // reborrowed. After consume, the source type's own method still takes precedence.
    if (adapter && callee.base() && node(callee.base()).kind == NodeKind::Unary &&
        (node(callee.base()).op == TokenKind::Borrow ||
         node(callee.base()).op == TokenKind::Inout ||
         node(callee.base()).op == TokenKind::Consume)) {
        const auto operand = node(callee.base()).operand();
        bool own = false;
        if (node(callee.base()).op == TokenKind::Consume &&
            (node(operand).kind != NodeKind::Index || !slice_index(operand))) {
            auto type = expression(operand);
            if (!type) {
                return {};
            }
            own = owns_method(type, callee.name);
        }
        if (!own) {
            return iteration_adapter(id);
        }
    }
    sem::FunctionId target;
    sem::TypeId owner_type;
    NodeId receiver;
    std::string callee_name;
    if (auto generated = iteration_callees_.find(id.value); generated != iteration_callees_.end()) {
        target = generated->second;
        callee_name = sem_.functions[target.value].qualified_name;
    } else if (callee.kind == NodeKind::Name) {
        callee_name = name(callee.name);
        if (value_binding(callee.name) || named_global(callee_name, id) ||
            (sem_.functions[function_.value].closure &&
             sem_.functions[function_.value].outer_bindings.contains(callee.name.value))) {
            return indirect_call(id, expression(syntax.callee()));
        }
        target = named_function(callee_name, id);
    } else if (!generic_context_.empty() && callee.kind == NodeKind::Member && callee.base() &&
               node(callee.base()).kind == NodeKind::Name &&
               !value_binding(node(callee.base()).name) &&
               effect_variable_misuse(callee.base(), node(callee.base()).name,
                                      "it has no operations of its own to perform")) {
        for (auto argument : arguments) {
            expression(node(argument).operand());
        }
        return {};
    } else if (auto effect = callee.kind == NodeKind::Member && callee.base()
                                 ? effect_named(callee.base(), id)
                                 : sem::ProtocolId{}) {
        if (sem_.protocols[effect.value].suspending) {
            if (auto type = suspending_perform(id, effect)) {
                return *type;
            }
        }
        if (!perform_target(id, effect, target, owner_type, receiver)) {
            for (auto argument : arguments) {
                expression(node(argument).operand());
            }
            return {};
        }
        callee_name = sem_.functions[target.value].qualified_name;
    } else if (callee.kind == NodeKind::Member && callee.base() && !enclosing_.empty() &&
               !value_binding(node(callee.base()).name) &&
               nested_type(type_spelling(syntax.callee()), id, false)) {
    } else if (callee.kind == NodeKind::Member && callee.base()) {
        auto base = node(callee.base());
        if (base.kind == NodeKind::Name && !value_binding(base.name) &&
            imported_module(base.name, id)) {
            callee_name = name(base.name) + "." + name(callee.name);
            if (named_global(callee_name, id)) {
                return indirect_call(id, expression(syntax.callee()));
            }
            target = named_function(callee_name, id);
        } else {
            auto static_type = base.kind == NodeKind::Name && value_binding(base.name)
                                   ? sem::TypeId{}
                                   : expression_type(callee.base(), true);
            auto type = static_type;
            if (!type) {
                receiver = callee.base();
                type = expression(receiver);
            }
            if (!type) {
                return {};
            }
            owner_type = type;
            auto definition = sem_.types[type].definition ? sem_.types[type].definition : type;
            callee_name = type_name(definition) + "." + name(callee.name);
            if (!headers_complete_ && !methods_.contains(callee_name)) {
                auto declaration = sem_.types[definition].declaration;
                auto members_span = c_.ast.children(declaration);
                std::vector<NodeId> members(members_span.begin(), members_span.end());
                if (auto synthesized = synthesized_members_.find(declaration.value);
                    synthesized != synthesized_members_.end()) {
                    members.insert(members.end(), synthesized->second.begin(),
                                   synthesized->second.end());
                }
                for (auto member : members) {
                    if (node(member).kind == NodeKind::Function &&
                        node(member).name == callee.name &&
                        (node(member).modifiers & CompileTime) &&
                        (node(member).modifiers & Static)) {
                        signature(member, definition);
                        break;
                    }
                }
            }
            if (auto found = methods_.find(callee_name); found != methods_.end()) {
                target = found->second;
            } else {
                target = protocol_method(type, callee.name, id);
            }
            if (target) {
                auto method = node(sem_.functions[target.value].syntax);
                bool is_static = method.modifiers & Static;
                if (is_static != bool(static_type)) {
                    error(id, "E0207",
                          is_static ? "call a static method through its type"
                                    : "this method requires an instance receiver");
                    return {};
                }
                if (!sem_.functions[target.value].requirement &&
                    !witness_accessible(target, definition, id)) {
                    visible(sem_.functions[target.value].syntax, id);
                }
            }
        }
    } else {
        return indirect_call(id, expression(syntax.callee()));
    }
    if (target && callee.name && name(callee.name) == "static_map" &&
        sem_.functions[target.value].qualified_name == "core.static_map") {
        return build_static_map(id, target, expected);
    }
    if (!target && receiver && adapter &&
        (!lazy_adapter_method(name(callee.name)) || iteration_source_type(owner_type))) {
        return iteration_adapter(id);
    }
    if (!target && receiver &&
        (callee_name.ends_with(".view") || callee_name.ends_with(".mutable_view"))) {
        if (auto brand = extent_brand(owner_type)) {
            return extent_view(id, receiver, brand, callee_name.ends_with(".mutable_view"));
        }
    }
    if (!target && receiver) {
        return indirect_call(id, member(syntax.callee()));
    }
    if (!target && callee_name == "print" && arguments.size() == 1 &&
        node(node(arguments[0]).operand()).kind != NodeKind::Interpolation) {
        if (auto wrapper = print_wrapper(id)) {
            target = wrapper;
            callee_name = sem_.functions[wrapper.value].qualified_name;
        }
    }
    if (!target && (callee_name == "print" || callee_name == "assert")) {
        if (callee_name == "print" && sem_.functions[function_.value].const_function) {
            error(id, "E0351", "IO is unavailable in a pure const function");
        }
        if (arguments.size() != 1) {
            error(id, "E0207", "'" + callee_name + "' takes one argument");
            return {};
        }
        auto value = node(arguments[0]).operand();
        if (callee_name == "print" && node(value).kind == NodeKind::Interpolation) {
            return interpolated_print(id, value);
        }
        auto type = expression(value, callee_name == "assert" ? builtin(mir::Builtin::Bool)
                                                              : sem::TypeId{});
        if (callee_name == "assert") {
            mismatch(value, builtin(mir::Builtin::Bool), type);
        } else if (type && !sem_.types.scalar(type) && type != sem::builtin(mir::Builtin::String)) {
            error(value, "E0203", "print accepts a scalar or a static string");
        }
        info(id).resolution =
            callee_name == "print" ? sem::Resolution::Print : sem::Resolution::Assert;
        return info(id).type = builtin(mir::Builtin::Void);
    }
    if (!target && callee_name == "drop") {
        if (arguments.size() != 1) {
            error(id, "E0207", "drop takes one owned binding");
            return {};
        }
        auto value = node(arguments[0]).operand();
        expression(value);
        require_owned_binding(value);
        info(id).resolution = sem::Resolution::Drop;
        return info(id).type = builtin(mir::Builtin::Void);
    }
    auto constructed_type =
        !target && !owner_type ? expression_type(syntax.callee(), true) : sem::TypeId{};
    if (constructed_type && sem_.types[constructed_type].kind == sem::TypeKind::Record) {
        complete_type_headers(constructed_type);
        const auto& fields = sem_.types.record(constructed_type).fields;
        if (!sem_.types.record(constructed_type).union_layout &&
            std::any_of(fields.begin(), fields.end(),
                        [](const sem::Field& field) { return bool(field.initializer); }) &&
            !match_fields(id, constructed_type)) {
            return {};
        }
        constructed_type =
            infer_construction(constructed_type, syntax.callee(), sem_.slots(id, arguments));
        if (!constructed_type) {
            return {};
        }
    }
    auto constructed = constructed_type;
    if (constructed) {
        auto kind = sem_.types[constructed].kind;
        auto element = kind == sem::TypeKind::Reference ? sem_.types.pointer(constructed).element
                       : kind == sem::TypeKind::Owner   ? sem_.types.owner(constructed).element
                                                        : sem::TypeId{};
        if (element && sem_.types[element].kind == sem::TypeKind::Dynamic) {
            return dynamic_conversion(id, constructed);
        }
    }
    if (constructed && (sem_.types.scalar(constructed) ||
                        (local_parameter(constructed) && numeric_family(constructed).any()))) {
        if (arguments.size() != 1) {
            error(id, "E0207", "a scalar conversion takes one argument");
            return {};
        }
        auto value = node(arguments[0]).operand();
        auto label = name(node(arguments[0]).name);
        bool truncating = label == "truncating";
        if (!label.empty() && !truncating) {
            // Another language's label (`bitPattern:`, `exactly:`) would otherwise be
            // ignored, silently changing what the conversion means.
            auto removal = node(arguments[0]).span;
            removal.end = node(value).span.begin;
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0291",
                 "a scalar conversion takes no '" + label + ":' label",
                 node(arguments[0]).span,
                 {},
                 {"'" + type_name(constructed) +
                  "(x)' converts the value and traps when it is out of range; '" +
                  type_name(constructed) + "(truncating: x)' keeps the low bits of an integer"},
                 {{removal, "", false}}});
        }
        // An explicit wide integer literal must not overflow the target's
        // default Int before it reaches its destination. Keep ordinary checked
        // narrowing and truncating conversions on the original operand type.
        sem::TypeId context;
        if (!truncating && sem_.types.integer(constructed)) {
            auto dest = sem_.types.numeric(constructed);
            auto width = sem_.types.numeric(sem_.types.named("Int")).bits;
            if (node(value).kind == NodeKind::Integer &&
                (dest.bits > width || (dest.bits == width && !dest.is_signed))) {
                context = constructed;
            } else if (dest.is_signed && dest.bits > width && node(value).kind == NodeKind::Unary &&
                       node(value).op == TokenKind::Minus &&
                       node(node(value).operand()).kind == NodeKind::Integer) {
                context = constructed;
            }
        }
        auto type = expression(value, context);
        bool family = numeric_family(type).any() || numeric_family(constructed).any();
        if (truncating) {
            auto integral = [&](sem::TypeId t) {
                return sem_.types.integer(t) || numeric_family(t).integral();
            };
            if (type && !(integral(type) && integral(constructed))) {
                error(value, "E0203", "'truncating:' converts between integer types");
            }
        } else if (type && !(family ? numeric_cast_allowed(type, constructed)
                                    : cfg::scalar_cast_allowed(sem_.types, type, constructed))) {
            bool character =
                type == builtin(mir::Builtin::Char) || constructed == builtin(mir::Builtin::Char);
            error(value, "E0203",
                  character ? "Char converts only to or from integers or Char; convert "
                              "explicitly to an integer before a floating-point conversion"
                            : "this conversion requires integer or floating-point operands");
        }
        info(id).resolution = sem::Resolution::Cast;
        info(id).target = truncating ? 1 : 0;
        return info(id).type = constructed;
    }
    if (constructed && sem_.types[constructed].kind == sem::TypeKind::Record) {
        if (sem_.types.record(constructed).c_layout.opaque ||
            sem_.types.record(constructed).c_layout.flexible) {
            error(id, "E0803", "this imported C type is pointer-only and cannot be constructed");
            return {};
        }
        // Borrow validation trusts columns-view spans to be disjoint; only the validated
        // columns() and mutable_columns() constructors may create them.
        if (sem_.types.record(constructed).column_view) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0363",
                                 "a columns view is made by columns() or mutable_columns()",
                                 c_.ast[id].span,
                                 {},
                                 {"its spans are the columns of one collection; call "
                                  "`.columns()` or `.mutable_columns()` on a FixedColumns or "
                                  "Columns"},
                                 {}});
            return {};
        }
        auto fields = sem_.types.record(constructed).fields;
        if (sem_.types.record(constructed).union_layout) {
            if (arguments.size() != 1) {
                error(id, "E0282", "a union initializer names exactly one member");
                return {};
            }
            auto argument = arguments[0];
            for (uint32_t i = 0; i < fields.size(); ++i) {
                if (fields[i].name != name(node(argument).name)) {
                    continue;
                }
                check_field_access(constructed_type, i, argument);
                auto expected = fields[i].type;
                mismatch(node(argument).operand(), expected,
                         expression(node(argument).operand(), expected));
                require_owned(node(argument).operand());
                info(id).resolution = sem::Resolution::Constructor;
                info(id).target = i;
                return info(id).type = constructed;
            }
            error(argument, "E0282", "unknown union initializer member");
            return {};
        }
        bool unreliable = recovered(id) || incomplete(constructed);
        // Even a call with all fields matched can depend on a failed field header.
        // Continue checking its inputs, but never lower the incomplete constructor.
        silence(unreliable);
        auto slots = sem_.slots(id, arguments);
        if (fields.size() != slots.size()) {
            if (silence(unreliable)) {
                for (auto argument : arguments) {
                    // An incomplete closure needs the parameter it was meant for.
                    if (!incomplete_closure(node(argument).operand())) {
                        expression(node(argument).operand());
                    }
                }
                return info(id).type = constructed;
            }
            error(id, "E0207",
                  "construction of '" + callee_name + "' requires " +
                      std::to_string(fields.size()) + " fields");
            return {};
        }
        for (size_t i = 0; i < fields.size(); ++i) {
            auto argument = slots[i];
            check_field_access(constructed_type, static_cast<uint32_t>(i),
                               argument ? argument : id);
            if (!argument) {
                silence(!check_field_default(constructed_type, i));
                continue;
            }
            // A trailing closure supplies the last field, whatever its label.
            if (name(node(argument).name) != fields[i].name &&
                node(argument).op != TokenKind::LBrace && !silence(unreliable)) {
                error(argument, "E0207", "expected field label '" + fields[i].name + ":'");
            }
            auto expected = fields[i].type;
            mismatch(node(argument).operand(), expected,
                     expression(node(argument).operand(), expected));
            require_owned(node(argument).operand());
        }
        info(id).resolution = sem::Resolution::Constructor;
        return info(id).type = constructed;
    }
    if (!target) {
        if (silence(owner_type && incomplete(owner_type))) {
            for (auto argument : arguments) {
                expression(node(argument).operand());
            }
            return {};
        }
        if (!silence(failed_import(callee_name, id))) {
            error(syntax.callee(), "E0201", "unknown function '" + callee_name + "'");
        }
        return {};
    }
    size_t offset = receiver ? 1 : 0;
    // A call or callee the parser recovered, or a callee whose signature failed, may
    // have lost parameters or arguments: labels and arity are unreliable.
    bool unreliable = recovered(id) || recovered(sem_.functions[target.value].syntax) ||
                      sem_.functions[target.value].poisoned;
    if (sem_.functions[target.value].defaults) {
        if (!match_arguments(id, target, offset, callee_name, unreliable)) {
            if (silence(unreliable)) {
                for (auto argument : arguments) {
                    // An incomplete closure needs the parameter it was meant for.
                    if (!incomplete_closure(node(argument).operand())) {
                        expression(node(argument).operand());
                    }
                }
            }
            return {};
        }
        if (auto found = sem_.call_slots.find(id.value); found != sem_.call_slots.end()) {
            arguments = found->second;
            for (size_t i = 0; i < arguments.size(); ++i) {
                if (arguments[i]) {
                    continue;
                }
                if (!default_argument(target, i + offset)) {
                    silence(true);
                    continue;
                }
                // A literal byte view is an ordinary call in each omitting caller.
                auto value = default_syntax(target, i + offset);
                if (info(value).resolution == sem::Resolution::Function &&
                    sem_.types[info(value).type].kind == sem::TypeKind::Span) {
                    sem_.functions[function_.value].calls.push_back(value);
                }
            }
        }
    }
    bool map_method = receiver && meta::static_map_type(sem_.types, owner_type);
    if (map_method && arguments.size() == 1 &&
        (name(callee.name) == "get" || name(callee.name) == "get_copy" ||
         name(callee.name) == "contains")) {
        auto operand = node(arguments[0]).operand();
        auto key = sem_.types[owner_type].arguments[0].type;
        auto kind = sem_.types[key].kind;
        // The declared key provides context for narrow literals and leading-dot cases,
        // including inside a partially generic tuple or enum.
        if (sem_.types.integer(key) || kind == sem::TypeKind::Tuple ||
            kind == sem::TypeKind::Enum) {
            expression(operand, key);
            inferred_inputs_.insert(operand.value);
        }
    }
    auto applied = apply_signature(target, owner_type, syntax.callee(), id);
    if (!applied) {
        return {};
    }
    auto& signature = *applied;
    if (signature.parameters.size() > arguments.size() + offset ||
        (!signature.variadic && signature.parameters.size() != arguments.size() + offset)) {
        if (silence(unreliable)) {
            for (auto argument : arguments) {
                expression(node(argument).operand());
            }
            return info(id).type = signature.result;
        }
        error(id, "E0207",
              "'" + callee_name + "' expects " +
                  std::to_string(signature.parameters.size() - offset) + " arguments, found " +
                  std::to_string(arguments.size()));
        return {};
    }
    if (signature.unsafe) {
        require_unsafe(id);
    }
    require_cpu_features(target, id);
    if (receiver && signature.parameters[0].convention == mir::Convention::Inout &&
        !info(receiver).writable && info(receiver).place) {
        error(receiver, "E0206", "a mutating method requires mutable storage");
    }
    if (receiver && signature.parameters[0].convention == mir::Convention::Inout) {
        mark_written(receiver);
    }
    if (receiver && signature.parameters[0].convention == mir::Convention::Owned) {
        auto type = info(receiver).type;
        if (info(receiver).place && type && !sem_.types.copyable(type) &&
            node(receiver).kind == NodeKind::Name) {
            auto span = node(receiver).span;
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0220",
                 "'" + type_name(type) + "' cannot be copied into a consuming method",
                 span,
                 {},
                 {"transfer the binding with 'consume'"},
                 {{span, "(consume " + std::string(c_.sources.text(span)) + ")", true}}});
        } else {
            require_owned(receiver);
        }
    }
    // A borrowed receiver may be a computed value: lowering keeps it in a hidden
    // temporary for the statement. Mutating a temporary would lose the update.
    if (receiver && !info(receiver).place &&
        signature.parameters[0].convention == mir::Convention::Inout &&
        !exclusive_column_row(receiver, "a mutating method")) {
        c_.diagnostics.emit({Severity::Error,
                             "E0216",
                             "a mutating method requires named mutable storage",
                             node(receiver).span,
                             {},
                             {"bind the value with 'var' first; a temporary's mutation "
                              "would be lost"},
                             {}});
    }
    std::vector<NodeId> exclusive;
    for (size_t i = 0; i < arguments.size(); ++i) {
        if (i + offset >= signature.parameters.size()) {
            c_variadic_argument(arguments[i]);
            continue;
        }
        const auto& parameter = signature.parameters[i + offset];
        NodeId argument = arguments[i];
        if (!argument) {
            continue;
        }
        NodeId value = node(argument).operand();
        std::string label = name(node(argument).name);
        std::string expected_label = parameter.label == "_" ? "" : parameter.label;
        // A trailing closure supplies the last parameter, whatever its label.
        if (label != expected_label && node(argument).op != TokenKind::LBrace &&
            !silence(unreliable)) {
            std::string message = expected_label.empty()
                                      ? "this argument must be unlabeled"
                                      : "expected argument label '" + expected_label + ":'";
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0207",
                 message,
                 node(argument).span,
                 {},
                 {"parameter '" + parameter.name + "' is declared by '" + signature.name + "'"},
                 {}});
        }
        if (parameter.convention == mir::Convention::Out) {
            value = out_argument(value);
            if (!value) {
                continue;
            }
            exclusive.push_back(value);
        }
        if (parameter.convention == mir::Convention::Inout) {
            if (node(value).kind == NodeKind::Closure) {
                mismatch(value, parameter.type, expression(value, parameter.type));
                continue;
            }
            if (node(value).kind == NodeKind::Unary && node(value).op == TokenKind::Amp &&
                node(node(value).operand()).kind == NodeKind::Closure) {
                auto literal = node(node(value).operand()).span;
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0216",
                     "a closure literal passed inout is its own temporary; it takes no '&'",
                     node(value).span,
                     {},
                     {},
                     {{{literal.file, node(value).span.begin, literal.begin}, "", true, 0}}});
                continue;
            }
            if (node(value).kind != NodeKind::Unary || node(value).op != TokenKind::Amp) {
                error(value, "E0207", "pass an inout argument using '&' before mutable storage");
                continue;
            }
            value = node(value).operand();
            exclusive.push_back(value);
        }
        auto expected = parameter.type;
        auto actual = expression(value, expected);
        if (parameter.convention == mir::Convention::Inout ||
            parameter.convention == mir::Convention::Out) {
            mismatch(value, expected, actual);
        } else {
            value_mismatch(value, expected, actual);
        }
        if (parameter.convention == mir::Convention::Owned) {
            require_owned(value);
        }
        if (parameter.convention == mir::Convention::Inout && !info(value).place &&
            !exclusive_column_row(value, "an inout argument")) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0216",
                                 "an inout argument requires named mutable storage",
                                 node(value).span,
                                 {},
                                 {"bind the value with 'var' first; a temporary's mutation "
                                  "would be lost"},
                                 {}});
        }
        if (parameter.convention == mir::Convention::Inout && !info(value).writable &&
            (info(value).place || info(value).resolution != sem::Resolution::ColumnRow)) {
            error(value, "E0206", "an inout argument requires mutable storage");
        }
        if (parameter.convention == mir::Convention::Inout) {
            mark_written(value);
        }
        if (parameter.convention == mir::Convention::Out) {
            out_target(value);
        }
    }
    // Cheap call-local exclusivity belongs to borrow validation, not lowering.
    if (c_.options.borrow_check) {
        auto root = [&](NodeId place, NodeId& subscript) {
            subscript = {};
            while ((node(place).kind == NodeKind::Member || node(place).kind == NodeKind::Index) &&
                   info(place).resolution != sem::Resolution::Pointer && node(place).base()) {
                if (!subscript && info(place).resolution == sem::Resolution::Subscript) {
                    subscript = place;
                }
                place = node(place).base();
            }
            return place;
        };
        for (size_t i = 0; i < exclusive.size(); ++i) {
            for (size_t j = 0; j < i; ++j) {
                NodeId later, earlier;
                auto a = root(exclusive[i], later);
                auto b = root(exclusive[j], earlier);
                bool same = node(a).kind == NodeKind::Name && node(b).kind == NodeKind::Name &&
                            info(a).resolution == sem::Resolution::Local &&
                            info(b).resolution == sem::Resolution::Local &&
                            info(a).target == info(b).target;
                bool names = node(exclusive[i]).kind == NodeKind::Name &&
                             node(exclusive[j]).kind == NodeKind::Name &&
                             info(exclusive[i]).target == info(exclusive[j]).target;
                if (!names && !(same && (later || earlier))) {
                    continue;
                }
                Diagnostic diagnostic{Severity::Error,
                                      "E0211",
                                      "overlapping exclusive arguments",
                                      node(exclusive[i]).span,
                                      {{node(exclusive[j]).span, "first exclusive access"}},
                                      {},
                                      {}};
                if (!names) {
                    auto subscript = later ? later : earlier;
                    diagnostic.notes.push_back("each subscript passed inout calls " +
                                               name(sem_.functions[info(subscript).target].name) +
                                               ", which borrows the whole '" + name(node(a).name) +
                                               "' until the call returns");
                    auto collection = node(subscript).base();
                    if (sem_.functions[target.value].qualified_name == "core.swap" &&
                        node(collection).kind == NodeKind::Name &&
                        operator_available(OperatorKind::MutableSpan, info(collection).type)) {
                        diagnostic.notes.push_back("swap two elements with core.swap_at(" +
                                                   name(node(a).name) + ".mutable_span(), i, j)");
                    }
                }
                c_.diagnostics.emit(std::move(diagnostic));
            }
        }
    }
    auto primitive = sem_.functions[target.value].primitive;
    if (sem_.functions[target.value].raw_primitive == cfg::RawOp::OffsetOf) {
        auto type = signature.arguments[0].type;
        auto field = node(arguments[0]).operand();
        if (sem_.types[type].kind != sem::TypeKind::Record ||
            node(field).kind != NodeKind::String) {
            error(id, "E0283",
                  "offset_of requires a known struct or union type and a literal field name");
        } else {
            auto fields = sem_.types.record(type).fields;
            bool found = false;
            for (uint32_t i = 0; i < fields.size(); ++i) {
                if (fields[i].name != name(node(field).name)) {
                    continue;
                }
                check_field_access(type, i, field);
                info(id).integer = i;
                found = true;
            }
            if (!found) {
                error(field, "E0283", "offset_of names no stored field of this type");
            }
        }
    }
    if (cfg::raw_container(sem_.functions[target.value].raw_primitive)) {
        container_of(id, signature.arguments[0].type, signature.arguments[1].type,
                     node(arguments[1]).operand());
    }
    if (sem_.functions[target.value].naked && !sem_.functions[target.value].exported) {
        c_.diagnostics.emit({Severity::Error,
                             "E0827",
                             "a naked code block cannot be called: it has no calling convention",
                             node(id).span,
                             {{sem_.functions[target.value].span, "code block declared here"}},
                             {"name it in a sym operand (`b {block}`), or give it a calling "
                              "convention with @export(\"C\")"},
                             {}});
    }
    if (sem_.functions[target.value].gpu_entry) {
        std::string stage;
        if (auto syntax = sem_.functions[target.value].syntax) {
            for (auto attribute : c_.ast.children(node(syntax).attributes)) {
                auto spelling = name(node(attribute).name);
                if (spelling == "vertex" || spelling == "fragment") {
                    stage = std::string(spelling);
                }
            }
        }
        auto callee = name(sem_.functions[target.value].name);
        bool group = std::any_of(sem_.entries.begin(), sem_.entries.end(), [&](const auto& entry) {
            return entry.function == target && entry.group_threads;
        });
        c_.diagnostics.emit(
            {Severity::Error,
             "E0602",
             stage.empty() ? "a kernel runs only through a GPU dispatch"
                           : "a " + stage + " function runs only in a draw",
             node(id).span,
             {{sem_.functions[target.value].span,
               (stage.empty() ? "kernel" : stage + " function") + " declared here"}},
             {!stage.empty() ? "select its exported Metal symbol in the host application"
              : group
                  ? "dispatch it: device.run_groups(" + callee + ", groups: ..., arguments)"
                  : "dispatch it: device.run(" + callee + ", grid: ..., group: ..., arguments)"},
             {}});
    }
    if (sem_.functions[target.value].type_function && !constant_context_ &&
        !sem_.functions[function_.value].type_function) {
        error(id, "E0351", "a type function can only be called in a constant context");
    }
    if (id == become_call_) {
        become_signature_ = signature;
    }
    info(id).resolution =
        primitive == sem::Primitive::None ? sem::Resolution::Function : sem::Resolution::Primitive;
    info(id).target = target.value;
    if (owner_type && sem_.types[owner_type].kind == sem::TypeKind::Dynamic && receiver) {
        info(id).resolution = sem::Resolution::DynamicCall;
    }
    info(id).receiver = receiver;
    if (map_method) {
        const auto& method = sem_.functions[target.value].qualified_name;
        auto& queries = c_.metaprogramming.map_queries;
        if (method == "core.StaticMap.count") {
            queries[id.value] = meta::MapQuery::Count;
        } else if (arguments.size() == 1 &&
                   (method == "core.StaticMap.contains" || method == "core.StaticMap.get_copy" ||
                    method == "core.StaticMap.get")) {
            auto operand = node(arguments[0]).operand();
            auto query = info(operand).type;
            auto key = sem_.types[owner_type].arguments[0].type;
            if (query == key) {
                if (method != "core.StaticMap.get") {
                    queries[id.value] = method.ends_with(".contains") ? meta::MapQuery::Contains
                                                                      : meta::MapQuery::GetCopy;
                }
            } else if (query && !sem_.types.symbolic(query) && !sem_.types.symbolic(key)) {
                bool string_key = key == builtin(mir::Builtin::String);
                bool bytes = sem_.types[query].kind == sem::TypeKind::Span &&
                             !sem_.types.span(query).writable &&
                             sem_.types.span(query).element == builtin(mir::Builtin::U8);
                if (!string_key || !bytes) {
                    error(operand, "E0364",
                          "expected a static map key of type " + sem_.types[key].name +
                              (string_key ? " or ReadSpan<u8>" : ""));
                }
            }
        }
    }
    info(id).arguments = std::move(signature.arguments);
    if (info(id).resolution == sem::Resolution::DynamicCall &&
        !sem_.functions[target.value].evidence.empty()) {
        // Dynamic witnesses expect erased effect handlers, including the effects bound
        // by associated-effect arguments.
        std::vector<std::pair<sem::TypeId, mir::Convention>> handlers;
        const auto& callee = sem_.functions[target.value];
        sem::Substitution self{{callee.generics.front().value, info(id).arguments.front()}};
        for (const auto& slot : sem::concrete_evidence(sem_, callee, self)) {
            if (slot.effect) {
                handlers.emplace_back(effect_object(slot.effect), slot.convention);
            }
        }
        if (!effect_arguments(id, handlers)) {
            return {};
        }
    } else if (!signature.evidence.empty()) {
        sem_.evidence[id.value] = std::move(signature.evidence);
    }
    if (signature.row) {
        sem_.row_arguments[id.value] = std::move(*signature.row);
    }
    if (primitive == sem::Primitive::None) {
        sem_.functions[function_.value].calls.push_back(id);
    }
    return info(id).type = signature.result;
}
sem::TypeId Collector::expression_impl(NodeId id, sem::TypeId expected) {
    // expression() resolves cached inputs and enforces the depth bound before
    // allocating this dispatch frame.
    auto syntax = node(id);
    if (syntax.kind == NodeKind::Name && builder_binding(id)) {
        error(id, "E0355", "a builder may be used only through #field or #finish");
        return {};
    }
    if (syntax.kind == NodeKind::Name) {
        if (auto row = column_alias(id)) {
            return column_alias_row(id, row);
        }
    }
    if (sem_.iteration_reborrows.contains(id.value)) {
        auto source = expression(syntax.operand());
        if (!source || sem_.types[source].kind != sem::TypeKind::Span ||
            !info(syntax.operand()).place) {
            error(id, "E0252", "span iteration requires a span place");
            return {};
        }
        const auto span = sem_.types.span(source);
        bool writable = syntax.op == TokenKind::Inout;
        if (writable && !span.writable) {
            error(id, "E0206", "mutable iteration requires a WriteSpan");
            return {};
        }
        info(id).resolution = sem::Resolution::SpanReborrow;
        return info(id).type = sem_.types.span(span.element, writable);
    }
    sem::TypeId type;
    if (syntax.kind == NodeKind::Name || syntax.kind == NodeKind::Member) {
        bool failed_constant = false;
        if (auto constant = constant_reference(id, &failed_constant)) {
            return constant;
        }
        if (silence(failed_constant)) {
            return {};
        }
    }
    switch (syntax.kind) {
    case NodeKind::IfExpression:
        return info(id).type = if_value(id, expected);
    case NodeKind::SwitchExpression:
        return info(id).type = switch_value(id, expected);
    case NodeKind::Await:
        return await_expression(id);
    case NodeKind::GpuNative:
        return gpu_native_expression(id);
    case NodeKind::AsmBlock:
        return asm_block_expression(id);
    case NodeKind::Asm:
        return asm_expression(id);
    case NodeKind::Directive:
        return directive(id);
    case NodeKind::Closure:
        if (sem_.functions[function_.value].const_function) {
            error(id, "E0351", "closures are unavailable in a pure const function");
            return {};
        }
        return closure(id, expected);
    case NodeKind::Handler:
        return info(id).type = inline_handler(id);
    case NodeKind::Integer:
        return integer_literal(id, expected);
    case NodeKind::Floating: {
        type = literal_type(id, expected);
        bool concrete = sem_.types.floating(type);
        auto format =
            concrete ? cfg::float_format_of(sem_.types, type) : cfg::FloatFormat::Binary64;
        if (!cfg::parse_float_literal(c_.sources.text(syntax.span), format, info(id).floating)) {
            const char* largest[] = {"the largest finite f16 is 65504",
                                     "the largest finite bf16 is about 3.3895314e38",
                                     "the largest finite f32 is about 3.4028235e38",
                                     "the largest finite f64 is about 1.7976931348623157e308"};
            c_.diagnostics.emit({Severity::Error,
                                 "E0204",
                                 concrete
                                     ? "floating-point literal is outside the range of '" +
                                           type_name(type) + "': it rounds to infinity"
                                     : "floating-point literal is outside the range of every type "
                                       "satisfying '" +
                                           type_name(type) + "'",
                                 node(id).span,
                                 {},
                                 {largest[static_cast<int>(format)]},
                                 {}});
        } else if (!concrete && type) {
            record_generic_literal({id, type, 0, false, true});
        }
        info(id).constant = true;
        break;
    }
    case NodeKind::Boolean:
        type = builtin(mir::Builtin::Bool);
        info(id).integer = syntax.op == TokenKind::True;
        info(id).constant = true;
        break;
    case NodeKind::Byte:
        type = builtin(mir::Builtin::U8);
        info(id).integer = static_cast<unsigned char>(c_.atoms.get(syntax.name).front());
        info(id).constant = true;
        break;
    case NodeKind::Character:
        type = builtin(mir::Builtin::Char);
        info(id).integer = decode_utf8_scalar(c_.atoms.get(syntax.name)).value_or(0);
        info(id).constant = true;
        break;
    case NodeKind::Interpolation:
        return interpolation(id);
    case NodeKind::Bytes:
        type = builtin(mir::Builtin::Bytes);
        break;
    case NodeKind::String:
        type = builtin(mir::Builtin::String);
        break;
    case NodeKind::Nil:
        if (expected && (sem_.types[expected].kind == sem::TypeKind::Pointer ||
                         sem_.types[expected].kind == sem::TypeKind::Function)) {
            info(id).constant = true;
            info(id).integer = 0;
            type = expected;
            break;
        }
        if (!expected || sem_.types[expected].kind != sem::TypeKind::Enum ||
            sem_.types.enumeration(expected).family != mir::EnumFamily::Optional) {
            error(id, "E0203", "nil needs an Optional, raw pointer, or function pointer context");
            return {};
        }
        info(id).resolution = sem::Resolution::Variant;
        info(id).target = 0;
        type = expected;
        break;
    case NodeKind::Name: {
        uint32_t found = local(syntax.name);
        if (!found && (sem_.functions[function_.value].closure ||
                       sem_.functions[function_.value].inline_handler)) {
            const auto& function = sem_.functions[function_.value];
            if (function.owner) {
                auto fields = sem_.types.record(function.owner).fields;
                for (uint32_t i = 0; i < fields.size(); ++i) {
                    if (fields[i].name == name(syntax.name)) {
                        auto& used = sem_.functions[function_.value].captures_used;
                        used.resize(std::max<size_t>(used.size(), fields.size()));
                        used[i] = true;
                        info(id).resolution = sem::Resolution::Capture;
                        info(id).target = i;
                        info(id).place = true;
                        info(id).writable = function.mutates_captures() && fields[i].mutable_field;
                        return info(id).type = fields[i].type;
                    }
                }
            }
            if (auto outer = function.outer_bindings.find(syntax.name.value);
                outer != function.outer_bindings.end()) {
                c_.diagnostics.emit(missing_capture(function, syntax, outer->second));
                return {};
            }
        }
        if (!found) {
            auto parameter = generic_parameter(syntax.name);
            if (parameter && sem_.types.parameter(parameter).size) {
                bool flag = sem_.types.parameter(parameter).boolean;
                auto value_type = flag ? builtin(mir::Builtin::Bool) : sem_.types.named("Int");
                if (auto found = expansion_substitutions_.find(parameter.value);
                    found != expansion_substitutions_.end()) {
                    info(id).constant = true;
                    info(id).integer = found->second.size.value;
                    return info(id).type = value_type;
                }
                // A flag selects code, so each instance is collected with its value known.
                if (flag) {
                    sem_.functions[function_.value].staged = true;
                }
                info(id).resolution = sem::Resolution::SizeParameter;
                info(id).target = parameter.value;
                type = value_type;
                break;
            }
            if (constant_context_) {
                auto type = parameter && !sem_.types.parameter(parameter).size
                                ? sem_.types.substitute(sem_.types.parameter(parameter).type,
                                                        expansion_substitutions_)
                                : named_type(name(syntax.name), id);
                if (type) {
                    auto value = type_constant(type, syntax.span);
                    c_.metaprogramming.resolved[id.value] = value;
                    return info(id).type = c_.metaprogramming[value].type;
                }
            }
            bool region = name(syntax.name) == "region" && !constant_context_;
            if (region) {
                if (auto type = region_expression(id)) {
                    return type;
                }
            }
            if (auto global = global_reference(id)) {
                return global;
            }
            auto reported = c_.diagnostics.all().size();
            if (auto function = function_value(id)) {
                return function;
            }
            if (c_.diagnostics.all().size() == reported) {
                if (region && region_handle_type()) {
                    report_missing_region(id);
                } else {
                    error(id, "E0201", "unknown name '" + name(syntax.name) + "'");
                }
            }
            return {};
        }
        auto& binding = sem_.functions[function_.value].locals[found];
        binding.used = true;
        info(id).resolution = sem::Resolution::Local;
        info(id).target = found;
        info(id).place = true;
        info(id).writable = binding.mutable_local;
        type = binding.type;
        break;
    }
    case NodeKind::Call:
        return call(id, expected);
    case NodeKind::Member:
        return member(id, expected);
    case NodeKind::Tuple: {
        std::vector<sem::TypeId> elements;
        auto values = c_.ast.children(id);
        std::vector<sem::Field> expected_fields;
        if (expected && sem_.types[expected].kind == sem::TypeKind::Tuple) {
            expected_fields = sem_.types.record(expected).fields;
        }
        for (size_t i = 0; i < values.size(); ++i) {
            auto wanted = i < expected_fields.size() ? expected_fields[i].type : sem::TypeId{};
            auto element = expression(values[i], wanted);
            require_owned(values[i]);
            if (!element) {
                return {};
            }
            if (element == sem::builtin(mir::Builtin::Void) ||
                element == builtin(mir::Builtin::Never)) {
                error(values[i], "E0203",
                      "tuple elements need a storable type; annotate terminating expressions");
                return {};
            }
            elements.push_back(element);
        }
        type = sem_.types.tuple(elements);
        break;
    }
    case NodeKind::Index: {
        if (recovered(id)) {
            expression(syntax.base());
            silence(true);
            return {};
        }
        bool base_checked = false;
        if (slice_index(id, &base_checked)) {
            return info(id).type = slice(id, false);
        }
        auto base = base_checked ? info(syntax.base()).type : expression(syntax.base());
        auto base_kind = base ? sem_.types[base].kind : sem::TypeKind::Error;
        if (vector_lanes(base)) {
            type = vector_lane(id, base);
            if (!type) {
                return {};
            }
            break;
        }
        if (column_element(base)) {
            type = column_row(id, base);
            if (!type) {
                return {};
            }
            break;
        }
        if (base && base_kind != sem::TypeKind::Pointer && base_kind != sem::TypeKind::Span &&
            base_kind != sem::TypeKind::Array) {
            type = subscript(id, base);
            if (!type) {
                return {};
            }
            break;
        }
        auto index = expression(syntax.rhs(), sem_.types.named("Int"));
        if (auto brand = index ? index_brand(index) : sem::TypeId{}) {
            auto span_brand = base && base_kind == sem::TypeKind::Span ? sem_.types.span(base).brand
                                                                       : sem::TypeId{};
            // An erased extent (a re-checked expansion) indexes as its checked value.
            bool real = sem_.types.brand(brand);
            if (base && real && span_brand != brand) {
                std::vector<std::string> notes;
                std::vector<FixIt> fixes;
                if (base_kind != sem::TypeKind::Span) {
                    notes.push_back("an index of an extent indexes spans of that extent");
                } else if (!span_brand) {
                    notes.push_back("this span has no extent: view it with '" +
                                    sem_.types[brand].name +
                                    ".view(...)' or name it in the "
                                    "extent block");
                } else {
                    notes.push_back("the span has extent '" + sem_.types[span_brand].name +
                                    "'; spans of different extents need not have the same count");
                }
                notes.push_back("'" + std::string(c_.sources.text(node(syntax.rhs()).span)) +
                                ".value' is the index as a checked Int");
                auto end = node(syntax.rhs()).span;
                fixes.push_back({{end.file, end.end, end.end}, ".value", false});
                c_.diagnostics.emit({Severity::Error,
                                     "E0293",
                                     "an index of extent '" + sem_.types[brand].name +
                                         "' cannot index '" + type_name(base) + "'",
                                     node(syntax.rhs()).span,
                                     {},
                                     std::move(notes),
                                     std::move(fixes)});
                return {};
            }
            if (base && base_kind == sem::TypeKind::Span) {
                if (real) {
                    sem_.in_range_indexes.insert(id.value);
                }
                sem_.branded_indexes.insert(id.value);
                index = sem_.types.named("Int");
            }
        }
        if (base && index && !sem_.types.integer(index)) {
            index_error(id, base, index);
        } else if (index && !sem_.types.integer(index)) {
            error(syntax.rhs(), "E0203", "index must be an integer");
        }
        if (base && sem_.types[base].kind == sem::TypeKind::Pointer) {
            // Raw offsets have the same owned-element contract as raw.offset<T>.
            if (sem_.types.scoped(sem_.types.pointer(base).element)) {
                error(id, "E0217",
                      "raw pointer indexing requires an owned element type; "
                      "scoped descriptors cannot use raw offsets");
                return {};
            }
            return pointer_place(id, base);
        }
        if (base && sem_.types[base].kind == sem::TypeKind::Span) {
            type = sem_.types.span(base).element;
            info(id).place = true;
            info(id).writable = sem_.types.span(base).writable && !read_only_capture(syntax.base());
            break;
        }
        if (!base) {
            return {};
        }
        type = sem_.types.array(base).element;
        if (auto constant = c_.metaprogramming.resolved.find(syntax.base().value);
            constant != c_.metaprogramming.resolved.end() &&
            (info(syntax.rhs()).constant ||
             c_.metaprogramming.resolved.contains(syntax.rhs().value))) {
            auto index = evaluate_constant(syntax.rhs());
            if (!index) {
                return {};
            }
            auto slot = c_.metaprogramming[index].integer;
            const auto& elements = c_.metaprogramming[constant->second].elements;
            if (slot >= elements.size()) {
                error(id, "E0350", "constant index out of bounds");
                return {};
            }
            c_.metaprogramming.resolved[id.value] = elements[slot];
            return info(id).type = type;
        }
        info(id).place = info(syntax.base()).place;
        info(id).writable = info(syntax.base()).writable;
        break;
    }
    case NodeKind::ArrayRepeat: {
        auto vector = vector_lanes(expected) ? expected : sem::TypeId{};
        auto target = vector ? vector_lanes(vector) : expected;
        auto wanted = target && sem_.types[target].kind == sem::TypeKind::Array
                          ? sem_.types.array(target).element
                          : sem::TypeId{};
        auto count = wanted && inferred_repeats_.contains(id.value) ? sem_.types.array(target).count
                                                                    : resolve_size(syntax.extent());
        auto value = syntax.repeat_value();
        auto element = expression(value, wanted);
        if (!element) {
            return {};
        }
        if (element == builtin(mir::Builtin::Void) || element == builtin(mir::Builtin::Never)) {
            error(value, "E0203",
                  "array elements need a storable type; annotate terminating expressions");
            return {};
        }
        if (!sem_.types.copyable(element)) {
            Diagnostic diagnostic{Severity::Error,
                                  "E0220",
                                  "array repetition requires a Copyable element type",
                                  node(value).span,
                                  {},
                                  {"repetition requires Copyable even for counts zero and one; "
                                   "use an element list for noncopyable values"},
                                  {}};
            if (auto origin = sem_.types[element].origin; origin.file) {
                diagnostic.labels.push_back({origin, "element type declared here"});
            }
            c_.diagnostics.emit(std::move(diagnostic));
            return {};
        }
        require_owned(value);
        if (sem_.types.scoped(element) && !cfg::descriptor_shape(sem_.types, element)) {
            error(id, "E0217", "scoped arrays cannot contain guards or noncopyable owned metadata");
            return {};
        }
        type = sem_.types.array(element, count);
        if (vector && !(type = vector_literal(id, vector, type))) {
            return {};
        }
        break;
    }
    case NodeKind::Array: {
        if (expected && sem_.types[expected].definition && !collection_helper(expected).empty()) {
            type = collection_literal(id, expected);
            if (!type) {
                return {};
            }
            break;
        }
        auto vector = vector_lanes(expected) ? expected : sem::TypeId{};
        auto target = vector ? vector_lanes(vector) : expected;
        sem::TypeId element;
        if (target && sem_.types[target].kind == sem::TypeKind::Array) {
            element = sem_.types.array(target).element;
        }
        auto values = c_.ast.children(id);
        for (auto value : values) {
            auto actual = expression(value, element ? element : sem::TypeId{});
            require_owned(value);
            if (!actual) {
                continue;
            }
            if (actual == builtin(mir::Builtin::Void)) {
                error(value, "E0203", "array elements cannot have type Void");
                return {};
            }
            if (info(value).no_completion) {
                continue;
            }
            if (!element) {
                element = actual;
            }
            mismatch(value, element, actual);
        }
        if (!element) {
            error(id, "E0203", "empty array needs a fixed-array type annotation");
            return {};
        }
        if (sem_.types.scoped(element) && !cfg::descriptor_shape(sem_.types, element)) {
            error(id, "E0217", "scoped arrays cannot contain guards or noncopyable owned metadata");
            return {};
        }
        type = sem_.types.array(element, values.size());
        if (vector && !(type = vector_literal(id, vector, type))) {
            return {};
        }
        break;
    }
    case NodeKind::Unary: {
        if (syntax.op == TokenKind::Out) {
            expression(syntax.operand());
            error(id, "E0847", "'out' marks the argument of an out parameter");
            return {};
        }
        if (syntax.op == TokenKind::Star) {
            // The expected pointee type is not the operand's pointer type.
            auto operand = expression(syntax.operand());
            if (!operand) {
                return {};
            }
            return payload_place(id, syntax.operand(), operand);
        }
        if (syntax.op == TokenKind::Question) {
            type = check_propagation(id);
            if (!type) {
                return {};
            }
            if (auto source = info(syntax.operand()).type; !sem_.types.movable(source)) {
                immovable_error(
                    syntax.span,
                    "'" + type_name(source) + "' is immovable; '?' would move its payload out",
                    source, {"switch on a borrow of it to use the payload where it is"});
            }
            break;
        }
        if (syntax.op == TokenKind::Inout && node(syntax.operand()).kind == NodeKind::Index &&
            slice_index(syntax.operand())) {
            auto view = slice(syntax.operand(), true);
            if (view) {
                info(id).resolution = sem::Resolution::SliceWrite;
            }
            return info(id).type = view;
        }
        if (syntax.op == TokenKind::Minus && node(syntax.operand()).kind == NodeKind::Integer) {
            type = integer_literal(syntax.operand(), expected, true);
            info(id).integer = info(syntax.operand()).integer;
            info(id).floating = info(syntax.operand()).floating;
            info(id).constant = true;
            break;
        }
        auto operand = expression(syntax.operand(), expected);
        if (!operand) {
            return {};
        }
        if (operand == builtin(mir::Builtin::Never)) {
            // `consume` still names a binding, and no binding has type Never.
            if (syntax.op == TokenKind::Consume) {
                require_owned_binding(syntax.operand());
            }
            return info(id).type = operand;
        }
        auto raw = operand;
        if (syntax.op == TokenKind::Bang || syntax.op == TokenKind::Tilde ||
            syntax.op == TokenKind::Minus) {
            if (auto lanewise = vector_unary(id, syntax.op, raw)) {
                if (!*lanewise) {
                    return {};
                }
                type = *lanewise;
                break;
            }
        }
        if (syntax.op == TokenKind::Bang) {
            mismatch(syntax.operand(), builtin(mir::Builtin::Bool), operand);
            type = builtin(mir::Builtin::Bool);
        } else if (syntax.op == TokenKind::Amp || syntax.op == TokenKind::Borrow ||
                   syntax.op == TokenKind::Inout) {
            if (!c_addressable(syntax.operand())) {
                return {};
            }
            if (raw == builtin(mir::Builtin::Void)) {
                error(syntax.operand(), "E0203", "a Void expression has no value to borrow");
                return {};
            }
            // Borrow aggregates of views as a whole, but reborrow bare views through their
            // pointee. A ?Owned parameter must work for either representation.
            if (syntax.op != TokenKind::Amp && sem_.types.scoped(raw) &&
                !sem_.types.callable(raw) && sem_.types[raw].kind != sem::TypeKind::Parameter &&
                (!cfg::addressable_views(sem_.types, raw) || cfg::bare_view(sem_.types, raw))) {
                error(id, "E0217", "reborrow the pointee instead of a scoped view descriptor");
                return {};
            }
            // `borrow <expr>` borrows a hidden temporary; exclusive and raw addresses
            // of a temporary would expose a mutation that nothing can observe.
            if (!info(syntax.operand()).place && syntax.op != TokenKind::Borrow &&
                !exclusive_column_row(syntax.operand(), syntax.op == TokenKind::Inout
                                                            ? "an exclusive borrow"
                                                            : "a raw address")) {
                error(id, "E0216",
                      syntax.op == TokenKind::Inout
                          ? "an exclusive borrow requires named mutable storage"
                          : "a raw address requires named storage");
            }
            bool writable = syntax.op == TokenKind::Inout ||
                            (syntax.op == TokenKind::Amp && info(syntax.operand()).writable);
            if (syntax.op == TokenKind::Amp) {
                require_unsafe(id);
                if (!sem_.types.sized(raw)) {
                    error(id, "E0257",
                          "a raw pointer requires a sized pointee; use borrow or inout");
                    return {};
                }
            }
            if (writable && !info(syntax.operand()).writable) {
                error(id, "E0206", "storage is not mutable");
            }
            if (writable) {
                mark_written(syntax.operand());
            }
            type = sem_.types.pointer(raw, writable, syntax.op != TokenKind::Amp);
        } else if (syntax.op == TokenKind::Consume) {
            require_owned_binding(syntax.operand());
            type = operand;
            if (!sem_.types.movable(operand)) {
                auto keyword = node(id).span;
                keyword.end = std::min(keyword.end, keyword.begin + 7);
                immovable_error(
                    node(id).span,
                    "'" + type_name(operand) + "' is immovable; 'consume' cannot move it", operand,
                    {"an immovable value stays where it was placed; pass it to a "
                     "borrowing, inout or out parameter instead"},
                    {{keyword, "borrow", false}});
            }
        } else if (syntax.op == TokenKind::Tilde && !sem_.types.integer(raw) &&
                   !numeric_family(raw).integral()) {
            error(id, "E0203", "bitwise complement requires an integer operand");
        } else if (syntax.op == TokenKind::Minus && !sem_.types.integer(raw) &&
                   !sem_.types.floating(raw) && !numeric_family(raw).any()) {
            type = resolve_operator(id, OperatorKind::Negate, raw, syntax.operand());
            if (!type) {
                return {};
            }
        } else if (!sem_.types.integer(raw) && !sem_.types.floating(raw) &&
                   !numeric_family(raw).any()) {
            error(id, "E0203", "this unary operator requires a numeric operand");
        } else {
            type = operand;
        }
        break;
    }
    case NodeKind::Binary: {
        if (syntax.op == TokenKind::QuestionQuestion) {
            return info(id).type = coalesce(id, expected);
        }
        if (syntax.op == TokenKind::At) {
            return info(id).type = matrix_product(id);
        }
        if (syntax.op == TokenKind::Implies) {
            error(id, "E0400", "implication is available only in specifications and proof code");
            return {};
        }
        if (syntax.op == TokenKind::RangeOpen || syntax.op == TokenKind::RangeClosed) {
            return info(id).type = range_value(id, expected);
        }
        bool logical = syntax.op == TokenKind::AndAnd || syntax.op == TokenKind::OrOr;
        auto kind = binary_operator_kind(syntax.op);
        bool scaled = kind == OperatorKind::Multiply || kind == OperatorKind::Divide;
        // A comparison's operands do not take its result type: in `if (if c { a } else
        // { b }) > 0` the condition's Bool says nothing about the operands.
        bool compares = kind == OperatorKind::Equals || kind == OperatorKind::Compare;
        auto operand_expected = compares ? sem::TypeId{} : expected;
        sem::TypeId lhs, rhs;
        if (node(syntax.lhs()).kind == NodeKind::Nil &&
            (syntax.op == TokenKind::EqualEqual || syntax.op == TokenKind::BangEqual)) {
            rhs = expression(syntax.rhs());
            lhs = expression(syntax.lhs(), rhs);
        } else if (kind == OperatorKind::Multiply && numeric_literal(syntax.lhs())) {
            rhs = expression(syntax.rhs(), literal_type(syntax.lhs(), expected));
            auto scalar = scalar_context(OperatorKind::Multiply, rhs);
            bool numeric = rhs && (sem_.types.integer(rhs) || sem_.types.floating(rhs) ||
                                   numeric_family(rhs).any());
            lhs = expression(syntax.lhs(), scalar ? scalar : numeric && !expected ? rhs : expected);
        } else if (numeric_literal(syntax.lhs()) && !numeric_literal(syntax.rhs()) && !logical &&
                   node(syntax.rhs()).kind != NodeKind::Nil && syntax.op != TokenKind::ShiftLeft &&
                   syntax.op != TokenKind::ShiftRight &&
                   (!expected || kind == OperatorKind::Equals || kind == OperatorKind::Compare)) {
            // A numeric right operand supplies a left literal's type, except for shifts:
            // 1 << n must not narrow 1 to the type of n.
            rhs = expression(syntax.rhs());
            bool numeric = rhs && (sem_.types.integer(rhs) || sem_.types.floating(rhs) ||
                                   numeric_family(rhs).any());
            lhs = expression(syntax.lhs(), numeric ? rhs : operand_expected);
        } else {
            lhs =
                expression(syntax.lhs(), logical ? builtin(mir::Builtin::Bool) : operand_expected);
            auto scalar = scaled && !(known_lanes(lhs) && literal_vector(syntax.rhs()))
                              ? scalar_context(*kind, lhs)
                              : sem::TypeId{};
            rhs = expression(syntax.rhs(), scalar                                ? scalar
                                           : lhs == builtin(mir::Builtin::Never) ? sem::TypeId{}
                                                                                 : lhs);
        }
        if (!lhs || !rhs) {
            return {};
        }
        if (lhs == builtin(mir::Builtin::Never)) {
            lhs = rhs;
        }
        if (rhs == builtin(mir::Builtin::Never)) {
            rhs = lhs;
        }
        if (lhs == builtin(mir::Builtin::Never)) {
            return info(id).type = lhs;
        }
        if (auto lanewise = vector_operator(id, syntax.op, lhs, rhs)) {
            if (!*lanewise) {
                return {};
            }
            type = *lanewise;
            break;
        }
        if (lhs != rhs && kind && (user_operand(lhs) || user_operand(rhs))) {
            if (!scaled) {
                operand_mismatch(id, *kind, lhs, rhs);
                return {};
            }
            type = scalar_operator(id, *kind, lhs, rhs);
            if (!type) {
                return {};
            }
            break;
        }
        mismatch(syntax.rhs(), lhs, rhs);
        auto raw = lhs;
        bool comparison = syntax.op == TokenKind::EqualEqual || syntax.op == TokenKind::BangEqual ||
                          syntax.op == TokenKind::Less || syntax.op == TokenKind::LessEqual ||
                          syntax.op == TokenKind::Greater || syntax.op == TokenKind::GreaterEqual;
        bool equality = syntax.op == TokenKind::EqualEqual || syntax.op == TokenKind::BangEqual;
        bool native =
            logical || sem_.types.scalar(raw) || numeric_family(raw).any() ||
            (equality && (sem_.types[raw].kind == sem::TypeKind::Pointer ||
                          sem_.types[raw].kind == sem::TypeKind::Function)) ||
            (constant_context_ && equality && sem_.types[raw].kind == sem::TypeKind::TypeValue);
        if (!native) {
            if (!kind) {
                error(id, "E0203", "this operator is defined only for built-in integer types");
                return {};
            }
            if (lhs != rhs) {
                return {};
            }
            type = resolve_operator(id, *kind, raw, syntax.lhs());
            if (!type) {
                return {};
            }
            break;
        }
        if (logical) {
            mismatch(syntax.lhs(), builtin(mir::Builtin::Bool), lhs);
        } else if ((syntax.op == TokenKind::EqualEqual || syntax.op == TokenKind::BangEqual) &&
                   (sem_.types[raw].kind == sem::TypeKind::Pointer ||
                    sem_.types[raw].kind == sem::TypeKind::Function)) {
            // Raw equality compares addresses without loading the pointed-to value.
        } else if (constant_context_ && sem_.types[raw].kind == sem::TypeKind::TypeValue &&
                   (syntax.op == TokenKind::EqualEqual || syntax.op == TokenKind::BangEqual)) {
            // Compile-time canonical type identity, never a runtime scalar.
        } else if (!sem_.types.scalar(raw) && !numeric_family(raw).any()) {
            error(id, "E0203", "operator requires scalar operands");
        } else if (raw == sem::builtin(mir::Builtin::Bool) && !comparison) {
            error(id, "E0203", "arithmetic is not defined for Bool");
        } else if (raw == sem::builtin(mir::Builtin::Char) && !comparison) {
            error(id, "E0203",
                  "Char supports comparisons only; convert explicitly to an integer "
                  "for arithmetic");
        }
        if ((syntax.op == TokenKind::Percent || syntax.op == TokenKind::Amp ||
             syntax.op == TokenKind::Pipe || syntax.op == TokenKind::Caret ||
             syntax.op == TokenKind::ShiftLeft || syntax.op == TokenKind::ShiftRight ||
             syntax.op == TokenKind::WrapAdd || syntax.op == TokenKind::WrapSub ||
             syntax.op == TokenKind::WrapMul) &&
            !sem_.types.integer(raw) && !numeric_family(raw).integral()) {
            error(id, "E0203",
                  numeric_family(raw).floats
                      ? "this operator requires integer operands; '" + type_name(raw) +
                            "' may be a floating type"
                      : std::string("this operator requires integer operands"));
        }
        type = logical || comparison ? builtin(mir::Builtin::Bool) : lhs;
        break;
    }
    default:
        error(id, "E0102", "expression is not implemented in this compiler stage");
        return {};
    }
    return info(id).type = type;
}
NodeId Collector::out_argument(NodeId value) {
    if (node(value).kind == NodeKind::Unary && node(value).op == TokenKind::Out) {
        return node(value).operand();
    }
    auto span = node(value).span;
    if (node(value).kind == NodeKind::Unary && node(value).op == TokenKind::Amp) {
        c_.diagnostics.emit({Severity::Error,
                             "E0847",
                             "pass an out argument as 'out x'",
                             span,
                             {},
                             {"'&x' passes initialized storage to an inout parameter"},
                             {{{span.file, span.begin, span.begin + 1}, "out ", true}}});
        expression(node(value).operand());
        return {};
    } else {
        c_.diagnostics.emit({Severity::Error,
                             "E0847",
                             "pass an out argument as 'out x'",
                             span,
                             {},
                             {"an out parameter fills uninitialized storage the caller names"},
                             {{{span.file, span.begin, span.begin}, "out ", false}}});
    }
    expression(value);
    return {};
}
void Collector::out_target(NodeId place) {
    auto syntax = node(place);
    auto local = [&](NodeId name) -> const sem::Local* {
        if (node(name).kind != NodeKind::Name || info(name).resolution != sem::Resolution::Local) {
            return nullptr;
        }
        return &sem_.functions[function_.value].locals[info(name).target];
    };
    bool valid = false;
    if (local(place)) {
        valid = true;
    } else if (syntax.kind == NodeKind::Member &&
               info(place).resolution == sem::Resolution::Field) {
        auto base = local(syntax.base());
        valid = base && base->convention == mir::Convention::Out;
    } else if (syntax.kind == NodeKind::Member && name(syntax.name) == "pointee" && syntax.base() &&
               info(syntax.base()).type &&
               sem_.types[info(syntax.base()).type].kind == sem::TypeKind::Pointer) {
        require_unsafe(place);
        valid = sem_.types.pointer(info(syntax.base()).type).writable;
    }
    if (!valid) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0847",
             "an out argument names a local, a field of an out parameter or a raw pointee",
             syntax.span,
             {},
             {"out storage must hold no value until the call fills it"},
             {}});
        return;
    }
    mark_written(place);
}
} // namespace yugo::detail
