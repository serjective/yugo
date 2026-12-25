#include "collect.h"

namespace yugo::detail {
meta::ConstantId Collector::type_constant(sem::TypeId type, SourceSpan span) {
    meta::Value value;
    value.type = sem_.types.type_value_type();
    value.type_value = type;
    return c_.metaprogramming.intern(std::move(value), span);
}
sem::TypeId Collector::reflected_type(NodeId id) {
    auto syntax = node(id);
    if (auto found = c_.metaprogramming.resolved.find(id.value);
        found != c_.metaprogramming.resolved.end()) {
        if (c_.metaprogramming[found->second].type_value) {
            return c_.metaprogramming[found->second].type_value;
        }
    }
    if (syntax.kind == NodeKind::Directive) {
        auto result = directive(id);
        if (result && c_.metaprogramming.resolved.contains(id.value)) {
            auto value = c_.metaprogramming[c_.metaprogramming.resolved.at(id.value)];
            if (value.type_value) {
                return value.type_value;
            }
        }
        error(id, "E0353", "reflection requires a type argument");
        return {};
    }
    return resolve_type(id);
}
sem::TypeId Collector::directive(NodeId id) {
    auto errors = c_.diagnostics.error_count();
    auto syntax = node(id);
    auto spelling = name(syntax.name);
    std::vector<NodeId> arguments;
    for (auto argument : c_.ast.children(id)) {
        arguments.push_back(node(argument).operand());
    }
    auto fail = [&](std::string message) -> sem::TypeId {
        error(id, "E0353", std::move(message));
        return {};
    };
    if (spelling == "embed_bytes" || spelling == "embed_string") {
        auto slots = c_.ast.children(id);
        if (arguments.size() != 1 || node(slots[0]).name ||
            node(arguments[0]).kind != NodeKind::String) {
            error(id, "E0357", "#" + spelling + " requires one unlabeled string literal path");
            return {};
        }
        bool text = spelling == "embed_string";
        auto blob =
            yugo::load_resource(c_, node(arguments[0]).span, name(node(arguments[0]).name), text);
        if (!blob) {
            return {};
        }
        meta::Value value;
        value.type = builtin(text ? mir::Builtin::String : mir::Builtin::Bytes);
        value.blob = blob;
        auto result = value.type;
        c_.metaprogramming.resolved[id.value] =
            c_.metaprogramming.intern(std::move(value), syntax.span);
        return info(id).type = result;
    }
    if (arguments.empty()) {
        return fail("reflection query requires an argument");
    }
    if (spelling == "has_attribute" || spelling == "attribute" || spelling == "attributes") {
        return schema_query(id);
    }
    if (!query_context_ && function_ && sem_.functions[function_.value].type_function &&
        spelling != "error" && spelling != "finish" && spelling != "builder" &&
        spelling != "case") {
        return deferred_query(id);
    }
    if (spelling == "error") {
        auto slots = c_.ast.children(id);
        if ((arguments.size() != 1 && arguments.size() != 2) || node(slots[0]).name ||
            (arguments.size() == 2 && name(node(slots[1]).name) != "at")) {
            return fail("#error requires a StaticString and optional at: field or case descriptor");
        }
        auto value = evaluate_constant(arguments[0], builtin(mir::Builtin::String));
        if (value) {
            if (arguments.size() == 1) {
                error(id, "E0354",
                      c_.metaprogramming.text(c_.metaprogramming[value]).substr(0, 4096));
            } else if (auto at = evaluate_constant(arguments[1])) {
                auto descriptor = c_.metaprogramming[at];
                if (check_descriptor(descriptor, arguments[1])) {
                    if (!descriptor.declaration) {
                        return fail("this descriptor has no source declaration");
                    }
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0354",
                         c_.metaprogramming.text(c_.metaprogramming[value]).substr(0, 4096),
                         node(descriptor.declaration).span,
                         {{syntax.span, "compile-time error emitted here"}},
                         {},
                         {}});
                }
            }
        }
        return builtin(mir::Builtin::Void);
    }
    if (spelling == "finish" && arguments.size() == 1) {
        return builder_finish(id, arguments[0]);
    }
    if (spelling == "builder") {
        return fail("#builder must directly initialize a local binding");
    }

    bool value_type =
        node(c_.ast.children(id)[0]).name && name(node(c_.ast.children(id)[0]).name) == "of";
    NodeId declaration_subject;
    if (!value_type && spelling.starts_with("attribute") &&
        node(arguments[0]).kind == NodeKind::Type) {
        auto function = named_function(name(node(arguments[0]).name), arguments[0]);
        if (function) {
            declaration_subject = sem_.functions[function.value].syntax;
        }
    }
    const bool active_case = value_type && (spelling == "case_name" || spelling == "case_index" ||
                                            spelling == "case_payload");
    const auto call_count = sem_.functions[function_.value].calls.size();
    const auto callable_count = sem_.functions[function_.value].callable_calls.size();
    const auto conversion_count = sem_.functions[function_.value].dynamic_conversions.size();
    auto subject = declaration_subject ? builtin(mir::Builtin::Void)
                   : value_type        ? expression(arguments[0])
                                       : reflected_type(arguments[0]);
    if (value_type && !active_case) {
        // Checking an unevaluated subject must not schedule runtime specializations.
        sem_.functions[function_.value].calls.resize(call_count);
        sem_.functions[function_.value].callable_calls.resize(callable_count);
        sem_.functions[function_.value].dynamic_conversions.resize(conversion_count);
    }
    if (!subject) {
        return {};
    }
    if (sem_.types.opaque_id(subject) &&
        (spelling.starts_with("field") || spelling.starts_with("case") ||
         spelling.starts_with("method") || spelling.starts_with("generic_argument") ||
         spelling == "has_destructor")) {
        return fail("the representation of an opaque result is private");
    }
    if (sem_.types.symbolic(subject)) {
        if (field_default_context_ && !function_) {
            throw meta::Failure(syntax.span, "a field default cannot depend on generic parameters");
        }
        if ((!function_ && !checking_constant_member_ && !checking_predicate_ && !checking_size_) ||
            generic_context_.empty()) {
            return fail("dependent reflection requires a generic function or expanded region");
        }
        auto result = deferred_query(id);
        if (result == sem_.types.type_value_type()) {
            if (checking_size_) {
                return fail("a size is an Int, and this query gives a type");
            }
            return fail("dependent computed types require an explicit static region");
        }
        if (function_) {
            sem_.functions[function_.value].dependent_metadata = true;
        }
        return result;
    }
    if (!(spelling == "type_name" || spelling == "qualified_type_name" || spelling == "kind" ||
          spelling == "is_struct" || spelling == "is_enum" || spelling == "is_tuple" ||
          spelling == "is_fixed_array" || spelling == "is_pointer" || spelling == "is_reference" ||
          spelling == "is_span" || spelling == "is_integer" || spelling == "is_floating" ||
          spelling == "is_bool" || spelling == "is_char" || spelling == "is_void")) {
        complete_type_headers(subject);
    }
    auto kind = sem_.types[subject].kind;
    if (value_type && spelling == "case_payload") {
        if (arguments.size() != 2 || kind != sem::TypeKind::Enum) {
            return fail("#case_payload requires an enum value and a case index");
        }
        if (!info(arguments[0]).place) {
            return fail("#case_payload inspects a stored enum; bind the value first");
        }
        auto index = evaluate_constant(arguments[1], sem_.types.named("Int"));
        if (!index) {
            return {};
        }
        auto selected = static_cast<int64_t>(c_.metaprogramming[index].integer);
        const auto variants = sem_.types.enumeration(subject).variants;
        if (selected < 0 || selected >= static_cast<int64_t>(variants.size())) {
            return fail("#case_payload case index is out of range");
        }
        info(id).receiver = arguments[0];
        info(id).resolution = sem::Resolution::ReflectedCasePayload;
        info(id).target = static_cast<uint32_t>(selected);
        return info(id).type =
                   sem_.types.optional(sem_.types.pointer(variants[selected].payload, false, true));
    }
    if (value_type && (spelling == "case_name" || spelling == "case_index")) {
        if (arguments.size() != 1 || kind != sem::TypeKind::Enum) {
            return fail("runtime case queries require one enum value");
        }
        // Stored enums are inspected in place, so noncopyable values need no transfer.
        if (!info(arguments[0]).place) {
            require_owned(arguments[0]);
        }
        info(id).receiver = arguments[0];
        info(id).resolution = spelling == "case_name" ? sem::Resolution::ReflectedCaseName
                                                      : sem::Resolution::ReflectedCaseIndex;
        return info(id).type = (spelling == "case_name" ? builtin(mir::Builtin::String)
                                                        : sem_.types.named("Int"));
    }
    if (spelling == "case") {
        if (kind != sem::TypeKind::Enum || arguments.size() < 2) {
            return fail("#case requires an enum type and a case index");
        }
        auto index = evaluate_constant(arguments[1], sem_.types.named("Int"));
        if (!index) {
            return {};
        }
        auto slot = c_.metaprogramming[index].integer;
        auto variants = sem_.types.enumeration(subject).variants;
        if (slot >= variants.size()) {
            return fail("case index is out of bounds");
        }
        Node member{NodeKind::Member, syntax.span};
        member.name = c_.atoms.intern(variants[slot].name);
        auto member_id = c_.ast.add(member);
        sem_.info.resize(c_.ast.size());
        return construct_variant(id, member_id, subject, c_.ast.children(id).subspan(2));
    }
    meta::Value answer;
    answer.type = sem_.types.named("Int");
    auto string = [&](std::string text) {
        answer.type = builtin(mir::Builtin::String);
        answer.text = std::move(text);
    };
    auto boolean = [&](bool value) {
        answer.type = builtin(mir::Builtin::Bool);
        answer.integer = value;
    };
    auto type = [&](sem::TypeId type) {
        answer.type = sem_.types.type_value_type();
        answer.type_value = type;
    };
    auto index = [&](size_t position) -> uint64_t {
        if (position >= arguments.size()) {
            throw meta::Failure(syntax.span, "missing reflection index");
        }
        auto value = evaluate_constant(arguments[position], sem_.types.named("Int"));
        if (!value) {
            throw meta::Failure(syntax.span, "reflection index must be a constant Int");
        }
        return c_.metaprogramming[value].integer;
    };
    bool record = kind == sem::TypeKind::Record || kind == sem::TypeKind::Tuple;
    bool enumeration = kind == sem::TypeKind::Enum;
    auto fields = [&]() -> std::vector<sem::Field> {
        if (!record) {
            throw meta::Failure(syntax.span, "field query requires a struct or tuple");
        }
        auto result = sem_.types.record(subject).fields;
        if (sem_.types.record(subject).closure || sem_.types.record(subject).coroutine ||
            subject == builtin(mir::Builtin::Bytes)) {
            throw meta::Failure(syntax.span, "compiler implementation fields are opaque");
        }
        for (uint32_t field = 0; field < result.size(); ++field) {
            reflection_access(subject, field, id);
        }
        return result;
    };
    auto cases = [&]() -> std::vector<sem::Variant> {
        if (!enumeration) {
            throw meta::Failure(syntax.span, "case query requires an enum");
        }
        return sem_.types.enumeration(subject).variants;
    };
    size_t arity = 1;
    auto string_value = [&](std::string text) {
        meta::Value value;
        value.type = builtin(mir::Builtin::String);
        value.text = std::move(text);
        return c_.metaprogramming.intern(std::move(value), syntax.span);
    };
    auto integer_value = [&](uint64_t integer) {
        meta::Value value;
        value.type = sem_.types.named("Int");
        value.integer = integer;
        return c_.metaprogramming.intern(std::move(value), syntax.span);
    };
    auto descriptor_type = [&](std::string name,
                               std::vector<std::pair<std::string, sem::TypeId>> fields) {
        auto type = sem_.types.named(name);
        if (!type) {
            type = sem_.types.record(name);
            for (const auto& [name, field] : fields) {
                sem_.types.record(type).fields.push_back({name, field, false, {}});
            }
        }
        return type;
    };
    if (spelling.starts_with("attribute_") || spelling.starts_with("field_attribute_") ||
        spelling.starts_with("case_attribute_")) {
        auto declaration =
            declaration_subject ? declaration_subject : sem_.types[subject].declaration;
        size_t first = 1;
        std::string operation = spelling;
        if (spelling.starts_with("field_attribute") || spelling.starts_with("case_attribute")) {
            bool field = spelling.starts_with("field");
            auto slot = index(1);
            auto count = field ? fields().size() : cases().size();
            if (slot >= count) {
                return fail("attribute member index is out of bounds");
            }
            uint64_t current = 0;
            NodeId selected;
            for (auto member : c_.ast.children(declaration)) {
                if (node(member).kind == (field ? NodeKind::Field : NodeKind::EnumCase) &&
                    current++ == slot) {
                    selected = member;
                    break;
                }
            }
            declaration = selected;
            first = 2;
            const std::string_view prefix = field ? "field_" : "case_";
            operation = spelling.substr(prefix.size());
        }
        if (!declaration) {
            return fail("this type has no attribute-bearing declaration");
        }
        const auto attributes = attributes_for(declaration);
        if (operation == "attribute_count") {
            arity = first;
            answer.integer = attributes.size();
        } else {
            auto slot = index(first);
            if (slot >= attributes.size()) {
                return fail("attribute index is out of bounds");
            }
            const auto& attribute = attributes[slot];
            visible(attribute.schema, id);
            arity = first + 1;
            if (operation == "attribute_name") {
                string(attribute.name);
            } else if (operation == "attribute_argument_count") {
                answer.integer = attribute.arguments.size();
            } else if (operation == "attribute_argument") {
                arity = first + 2;
                auto argument = index(first + 1);
                if (argument >= attribute.arguments.size()) {
                    return fail("attribute argument index is out of bounds");
                }
                answer = c_.metaprogramming[attribute.arguments[argument]];
            } else {
                return fail("unknown attribute query");
            }
        }
    } else if (spelling == "fields" || spelling == "field_names" || spelling == "cases" ||
               spelling == "case_names") {
        bool field = spelling == "fields" || spelling == "field_names";
        bool names_only = spelling == "field_names" || spelling == "case_names";
        auto members = field ? fields() : std::vector<sem::Field>{};
        auto variants = field ? std::vector<sem::Variant>{} : cases();
        auto count = field ? members.size() : variants.size();
        auto element = builtin(mir::Builtin::String);
        if (!names_only) {
            element =
                field
                    ? descriptor_type("$meta.Field", {{"index", sem_.types.named("Int")},
                                                      {"name", builtin(mir::Builtin::String)},
                                                      {"type", sem_.types.type_value_type()},
                                                      {"is_mutable", builtin(mir::Builtin::Bool)}})
                    : descriptor_type("$meta.Case", {{"index", sem_.types.named("Int")},
                                                     {"name", builtin(mir::Builtin::String)},
                                                     {"payload_count", sem_.types.named("Int")}});
            sem_.types.record(element).metadata =
                field ? sem::MetadataKind::Field : sem::MetadataKind::Case;
        }
        answer.type = sem_.types.array(element, count);
        for (uint64_t i = 0; i < count; ++i) {
            auto name = string_value(field ? members[i].name : variants[i].name);
            if (names_only) {
                answer.elements.push_back(name);
                continue;
            }
            meta::Value descriptor;
            descriptor.type = element;
            descriptor.declaration_owner = subject;
            descriptor.declaration =
                reflection_declaration(subject, static_cast<uint32_t>(i), field);
            descriptor.member_index = static_cast<uint32_t>(i);
            descriptor.elements = {integer_value(i), name};
            if (field) {
                descriptor.elements.push_back(type_constant(members[i].type, syntax.span));
                meta::Value mut;
                mut.type = builtin(mir::Builtin::Bool);
                mut.integer = members[i].mutable_field;
                descriptor.elements.push_back(
                    c_.metaprogramming.intern(std::move(mut), syntax.span));
            } else {
                descriptor.elements.push_back(
                    integer_value(sem_.types.record(variants[i].payload).fields.size()));
            }
            answer.elements.push_back(
                c_.metaprogramming.intern(std::move(descriptor), syntax.span));
        }
    } else if (spelling == "type_name" || spelling == "qualified_type_name") {
        auto text = sem_.types[subject].name;
        if (spelling == "type_name") {
            auto end = text.find_first_of("<([");
            auto dot = text.substr(0, end).find_last_of('.');
            if (dot != std::string::npos) {
                text = (sem_.types.opaque_id(subject) ? "some " : "") + text.substr(dot + 1);
            }
        }
        string(std::move(text));
    } else if (spelling == "kind") {
        switch (kind) {
        case sem::TypeKind::Parameter:
            if (!sem_.types.opaque_id(subject)) {
                return fail("unsupported reflected type kind");
            }
            string("opaque");
            break;
        case sem::TypeKind::Record:
            string("struct");
            break;
        case sem::TypeKind::Enum:
            string("enum");
            break;
        case sem::TypeKind::Tuple:
            string("tuple");
            break;
        case sem::TypeKind::Array:
            string("array");
            break;
        case sem::TypeKind::Pointer:
            string("pointer");
            break;
        case sem::TypeKind::Reference:
            string("reference");
            break;
        case sem::TypeKind::Span:
            string("span");
            break;
        case sem::TypeKind::Owner:
            string("owner");
            break;
        case sem::TypeKind::Guard:
            string("guard");
            break;
        case sem::TypeKind::Function:
            string("function");
            break;
        case sem::TypeKind::Integer:
            string("integer");
            break;
        case sem::TypeKind::Float:
            string("floating");
            break;
        case sem::TypeKind::Bool:
            string("bool");
            break;
        case sem::TypeKind::Char:
            string("char");
            break;
        case sem::TypeKind::String:
            string("string");
            break;
        case sem::TypeKind::Void:
            string("void");
            break;
        case sem::TypeKind::ManualStorage:
            string("manual_storage");
            break;
        case sem::TypeKind::Cell:
            string("cell");
            break;
        case sem::TypeKind::Dynamic:
            string("dynamic");
            break;
        default:
            return fail("unsupported reflected type kind");
        }
    } else if (spelling == "array_count") {
        if (kind != sem::TypeKind::Array) {
            return fail("#array_count requires a fixed array");
        }
        answer.integer = sem_.types.array(subject).count.value;
    } else if (spelling == "array_type") {
        arity = 2;
        auto count = index(1);
        if (count > c_.module.target.layout.object_size_limit() ||
            subject == builtin(mir::Builtin::Void)) {
            return fail("invalid computed array shape");
        }
        type(sem_.types.array(subject, count));
    } else if (spelling == "has_destructor") {
        boolean(record && (sem_.types.record(subject).destructor ||
                           sem_.types.record(subject).declared_destructor));
    } else if (spelling == "is_union") {
        boolean(record && sem_.types.record(subject).union_layout);
    } else if (spelling == "is_repr_c") {
        boolean(record && sem_.types.record(subject).repr_c);
    } else if (spelling == "method_count" || spelling == "method_name" ||
               spelling == "method_type" || spelling == "method_is_static") {
        auto definition = sem_.types[subject].definition ? sem_.types[subject].definition : subject;
        if (!headers_complete_) {
            for (auto member : c_.ast.children(sem_.types[definition].declaration)) {
                if (node(member).kind == NodeKind::Function) {
                    signature(member, definition);
                }
            }
        }
        std::vector<sem::FunctionId> methods;
        for (uint32_t i = 1; i < sem_.functions.size(); ++i) {
            const auto& function = sem_.functions[i];
            if (!function.owner || function.requirement || function.expansion_origin ||
                node(function.syntax).kind == NodeKind::Deinit) {
                continue;
            }
            auto owner = sem_.types[function.owner].definition
                             ? sem_.types[function.owner].definition
                             : function.owner;
            if (owner == definition && accessible(function.syntax, id)) {
                methods.push_back(sem::FunctionId{i});
            }
        }
        if (spelling == "method_count") {
            answer.integer = methods.size();
        } else {
            arity = 2;
            auto slot = index(1);
            if (slot >= methods.size()) {
                return fail("method index is out of bounds");
            }
            const auto& function = sem_.functions[methods[slot].value];
            if (spelling == "method_name") {
                string(name(function.name));
            } else if (spelling == "method_is_static") {
                boolean(node(function.syntax).modifiers & Static);
            } else {
                // Methods with their own where clause (or in an extension) use copies of
                // the type's parameters, so substitute through the method's generics.
                auto environment = owner_substitution(function, subject);
                sem::FunctionType signature;
                signature.unsafe = function.unsafe;
                signature.result = sem_.types.substitute(function.result, environment);
                signature.borrow_contract =
                    sem::effective_borrow_contract(sem_.types, function, environment);
                for (const auto& parameter : function.parameters) {
                    signature.parameters.push_back(
                        sem_.types.substitute(parameter.type, environment));
                    signature.conventions.push_back(parameter.convention);
                }
                cfg::specialize_function_contract(sem_.types, signature);
                auto result = sem_.types.function(std::move(signature));
                if (sem_.types.symbolic(result)) {
                    return fail("generic method signatures require explicit method arguments");
                }
                type(result);
            }
        }
    } else if (spelling == "associated_type_count" || spelling == "associated_type_name" ||
               spelling == "associated_type") {
        auto definition = sem_.types[subject].definition ? sem_.types[subject].definition : subject;
        std::vector<NodeId> bindings;
        if (auto result = sem_.types.opaque_id(subject)) {
            for (const auto& binding : sem_.types.opaque(result).bindings) {
                bindings.push_back(binding.syntax);
            }
        } else {
            for (auto member : c_.ast.children(sem_.types[definition].declaration)) {
                if (node(member).kind == NodeKind::AssociatedBinding && accessible(member, id)) {
                    bindings.push_back(member);
                }
            }
        }
        if (spelling == "associated_type_count") {
            answer.integer = bindings.size();
        } else {
            arity = 2;
            auto slot = index(1);
            if (slot >= bindings.size()) {
                return fail("associated type index is out of bounds");
            }
            if (spelling == "associated_type_name") {
                string(name(node(bindings[slot]).name));
            } else {
                type(project_type(subject, node(bindings[slot]).name, id));
            }
        }
    } else if (spelling == "parameter_count" || spelling == "parameter_type" ||
               spelling == "result_type") {
        if (kind != sem::TypeKind::Function) {
            return fail("signature query requires a function type");
        }
        auto signature = sem_.types.function(subject);
        if (spelling == "parameter_count") {
            answer.integer = signature.parameters.size();
        } else if (spelling == "result_type") {
            type(signature.result);
        } else {
            arity = 2;
            auto slot = index(1);
            if (slot >= signature.parameters.size()) {
                return fail("parameter index is out of bounds");
            }
            type(signature.parameters[slot]);
        }
    } else if (spelling == "is_struct") {
        boolean(kind == sem::TypeKind::Record);
    } else if (spelling == "is_enum") {
        boolean(enumeration);
    } else if (spelling == "is_tuple") {
        boolean(kind == sem::TypeKind::Tuple);
    } else if (spelling == "is_fixed_array") {
        boolean(kind == sem::TypeKind::Array);
    } else if (spelling == "is_pointer") {
        boolean(kind == sem::TypeKind::Pointer);
    } else if (spelling == "is_reference") {
        boolean(kind == sem::TypeKind::Reference);
    } else if (spelling == "is_span") {
        boolean(kind == sem::TypeKind::Span);
    } else if (spelling == "is_integer") {
        boolean(kind == sem::TypeKind::Integer);
    } else if (spelling == "is_floating") {
        boolean(kind == sem::TypeKind::Float);
    } else if (spelling == "is_bool") {
        boolean(kind == sem::TypeKind::Bool);
    } else if (spelling == "is_char") {
        boolean(kind == sem::TypeKind::Char);
    } else if (spelling == "is_void") {
        boolean(kind == sem::TypeKind::Void);
    } else if (spelling == "is_copyable") {
        boolean(sem_.types.copyable(subject));
    } else if (spelling == "is_bitwise_copyable") {
        boolean(sem_.types.bitwise_copyable(subject));
    } else if (spelling == "is_sized") {
        boolean(sem_.types.sized(subject));
    } else if (spelling == "is_scoped") {
        boolean(sem_.types.scoped(subject));
    } else if (spelling == "is_send") {
        boolean(sem_.types.sendable(subject));
    } else if (spelling == "is_sync") {
        boolean(sem_.types.shareable(subject));
    } else if (spelling == "size_of" || spelling == "alignment_of" || spelling == "stride_of" ||
               spelling == "field_offset") {
        if (sem_.types.contains_opaque(subject, true)) {
            error(id, "E0353", "layout depends on an opaque result's private representation");
            return {};
        }
        cfg::LayoutQuery<sem::Types, sem::TypeId> layout(sem_.types, c_.module.target.layout);
        auto result = layout.layout(subject);
        if (!result) {
            return fail("type has no concrete target layout");
        }
        if (spelling == "alignment_of") {
            answer.integer = result->alignment;
        } else if (spelling != "field_offset") {
            answer.integer = result->size;
        } else {
            arity = 2;
            auto members = fields();
            auto slot = index(1);
            if (slot >= members.size()) {
                return fail("field index is out of bounds");
            }
            if (sem_.types.record(subject).fields[slot].c_layout.bitfield) {
                return fail("a C bitfield has no addressable field offset");
            }
            auto offset = layout.field_offset(subject, slot);
            if (!offset) {
                return fail("field has no concrete target layout");
            }
            answer.integer = *offset;
        }
    } else if (spelling == "field_count") {
        answer.integer = fields().size();
    } else if (spelling == "case_count") {
        answer.integer = cases().size();
    } else if (spelling == "generic_argument_count") {
        answer.integer = sem_.types[subject].arguments.size();
    } else if (spelling == "element_type") {
        if (kind == sem::TypeKind::Array) {
            type(sem_.types.array(subject).element);
        } else if (kind == sem::TypeKind::Pointer || kind == sem::TypeKind::Reference) {
            type(sem_.types.pointer(subject).element);
        } else if (kind == sem::TypeKind::Span) {
            type(sem_.types.span(subject).element);
        } else if (kind == sem::TypeKind::Owner && sem_.types.owner(subject).element) {
            type(sem_.types.owner(subject).element);
        } else {
            return fail("type has no reflected element type");
        }
    } else if (spelling == "generic_argument") {
        arity = 2;
        auto slot = index(1);
        auto actual = sem_.types[subject].arguments;
        if (slot >= actual.size()) {
            return fail("generic argument index is out of bounds");
        }
        if (actual[slot].type) {
            type(actual[slot].type);
        } else {
            answer.integer = actual[slot].size.value;
        }
    } else if (spelling == "field_name" || spelling == "field_type" ||
               spelling == "field_is_mutable") {
        arity = 2;
        auto members = fields();
        auto slot = index(1);
        if (slot >= members.size()) {
            return fail("field index is out of bounds");
        }
        if (spelling == "field_name") {
            string(members[slot].name);
        } else if (spelling == "field_type") {
            type(members[slot].type);
        } else {
            boolean(members[slot].mutable_field);
        }
    } else if (spelling == "case_name" || spelling == "case_payload_count" ||
               spelling == "case_payload_type" || spelling == "case_payload_label") {
        arity = spelling == "case_payload_type" || spelling == "case_payload_label" ? 3 : 2;
        auto members = cases();
        auto slot = index(1);
        if (slot >= members.size()) {
            return fail("case index is out of bounds");
        }
        auto payload = sem_.types.record(members[slot].payload).fields;
        if (spelling == "case_name") {
            string(members[slot].name);
        } else if (spelling == "case_payload_count") {
            answer.integer = payload.size();
        } else {
            auto field = index(2);
            if (field >= payload.size()) {
                return fail("case payload index is out of bounds");
            }
            if (spelling == "case_payload_type") {
                type(payload[field].type);
            } else {
                const auto& labels = members[slot].payload_labels;
                string(labels.empty() ? "" : labels[field]);
            }
        }
    } else if (spelling == "conforms") {
        arity = 2;
        if (arguments.size() != arity) {
            return fail("#conforms requires a type and protocol");
        }
        auto protocol = name(node(arguments[1]).name);
        if (protocol == "Copyable") {
            boolean(sem_.types.copyable(subject));
        } else if (protocol == "Movable") {
            boolean(sem_.types.movable(subject));
        } else if (protocol == "ConstValue") {
            boolean(sem_.types.const_value(subject));
        } else if (protocol == "BitwiseCopyable") {
            boolean(sem_.types.bitwise_copyable(subject));
        } else if (protocol == "ZeroValid") {
            boolean(sem_.types.zero_valid(subject));
        } else if (protocol == "AnyBitsValid") {
            boolean(sem_.types.any_bits_valid(subject));
        } else if (protocol == "Send") {
            boolean(sem_.types.sendable(subject));
        } else if (protocol == "Sync") {
            boolean(sem_.types.shareable(subject));
        } else if (sem::reflection_marker(protocol).read) {
            boolean(sem_.types.reflection_permissions(subject).contains(
                sem::reflection_marker(protocol)));
        } else {
            auto found = protocol_names_.find(lookup_key(protocol, arguments[1]));
            if (found == protocol_names_.end()) {
                return fail("unknown reflected protocol");
            }
            visible(sem_.protocols[found->second.value].syntax, arguments[1]);
            boolean(satisfies(subject, found->second));
        }
    } else {
        return fail("unknown reflection query '#" + spelling + "'");
    }
    if (arguments.size() != arity) {
        return fail("incorrect argument count for '#" + spelling + "'");
    }
    if (failed_since(errors)) {
        return {};
    }
    auto value = c_.metaprogramming.intern(std::move(answer), syntax.span);
    c_.metaprogramming.resolved[id.value] = value;
    return info(id).type = c_.metaprogramming[value].type;
}
} // namespace yugo::detail
