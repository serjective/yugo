#include "collect.h"

namespace yugo::detail {
NodeId Collector::default_syntax(sem::FunctionId target, size_t parameter) const {
    const auto& function = sem_.functions[target.value];
    if (!function.defaults) {
        return {};
    }
    auto syntax = c_.ast.children(function.syntax);
    auto offset = function.parameters.size() - syntax.size();
    return parameter < offset ? NodeId{} : c_.ast[syntax[parameter - offset]].initializer();
}
bool Collector::default_argument(sem::FunctionId target, size_t parameter) {
    auto value = default_syntax(target, parameter);
    if (!value) {
        return false;
    }
    const auto& function = sem_.functions[target.value];
    const auto& declared = function.parameters[parameter];
    if (function.poisoned || !declared.type) {
        return false;
    }
    if (cfg::exclusive(declared.convention) || function.requirement) {
        if (default_states_.try_emplace(value.value, DefaultState::Failed).second) {
            error(value, "E0239",
                  cfg::exclusive(declared.convention)
                      ? "an inout or out parameter cannot have a default argument"
                      : "protocol requirements cannot declare default arguments; give the "
                        "default to a conforming method");
        }
        return false;
    }
    return check_default_value(value, declared.type, function.owner, function.generics, false);
}
bool Collector::check_default_value(NodeId value, sem::TypeId type, sem::TypeId owner,
                                    std::span<const sem::ParameterId> generics, bool field) {
    if (c_.metaprogramming.resolved.contains(value.value)) {
        return true;
    }
    auto [state, fresh] = default_states_.try_emplace(value.value, DefaultState::Evaluating);
    if (!fresh) {
        if (state->second == DefaultState::TypedInitializer) {
            return true;
        }
        if (state->second == DefaultState::Evaluating) {
            state->second = DefaultState::Failed;
            error(value, "E0239",
                  field ? "this field default depends on itself"
                        : "this default argument depends on itself");
        }
        return false;
    }
    auto fail = [&](const std::string& message) {
        default_states_[value.value] = DefaultState::Failed;
        if (!message.empty()) {
            error(value, "E0239", message);
        }
        return false;
    };
    if (!type) {
        return fail({});
    }
    if (sem_.types.symbolic(type)) {
        return fail(
            field ? "a defaulted field's type cannot depend on generic parameters"
                  : "a defaulted parameter's type cannot depend on generic parameters or 'Self'");
    }
    const bool optional = sem_.types[type].kind == sem::TypeKind::Enum &&
                          sem_.types.enumeration(type).family == mir::EnumFamily::Optional;
    const bool constant_capable = meta::constant_capable(sem_.types, type);
    const bool byte_view = !field && sem_.types[type].kind == sem::TypeKind::Span &&
                           !sem_.types.span(type).writable &&
                           sem_.types.span(type).element == builtin(mir::Builtin::U8);
    const auto kind = node(value).kind;
    auto restricted = [&] {
        return "'" + type_name(type) + "' has no compile-time constants, so this " +
               (field ? "field" : "parameter");
    };
    if (!constant_capable) {
        if (field && sem_.types[type].kind == sem::TypeKind::Pointer) {
            if (kind != NodeKind::Nil) {
                return fail("a raw pointer field can only default to nil");
            }
        } else if (byte_view) {
            auto arguments = c_.ast.children(value);
            auto callee = kind == NodeKind::Call ? node(node(value).callee()) : Node{};
            if (callee.kind != NodeKind::Member || !callee.base() ||
                node(callee.base()).kind != NodeKind::Name || name(callee.name) != "string_bytes" ||
                arguments.size() != 1 ||
                node(node(arguments.front()).operand()).kind != NodeKind::String) {
                return fail("a ReadSpan<u8> parameter can only default to "
                            "core.string_bytes of a string literal");
            }
        } else if (!optional) {
            return fail(restricted() + " cannot have a default");
        } else if (kind != NodeKind::Nil && kind != NodeKind::Member) {
            return fail(restricted() + " can only default to its empty case, nil or .none");
        }
    }
    struct Saved {
        Collector& c;
        sem::FunctionId function = c.function_;
        std::vector<Scope> scopes = std::move(c.scopes_);
        std::vector<sem::ParameterId> generics = std::move(c.generic_context_);
        sem::TypeId self = c.self_type_;
        sem::Substitution substitutions = std::move(c.expansion_substitutions_);
        unsigned unsafe = c.unsafe_depth_;
        bool field_default = c.field_default_context_;
        ~Saved() {
            c.function_ = function;
            c.scopes_ = std::move(scopes);
            c.generic_context_ = std::move(generics);
            c.self_type_ = self;
            c.expansion_substitutions_ = std::move(substitutions);
            c.unsafe_depth_ = unsafe;
            c.field_default_context_ = field_default;
        }
    } saved{*this};
    function_ = {};
    scopes_ = {};
    generic_context_.assign(generics.begin(), generics.end());
    self_type_ = owner;
    expansion_substitutions_.clear();
    unsafe_depth_ = 0;
    field_default_context_ = field;
    // Lower typed initializers at each omission, without making views or
    // pointers part of the shared constant data.
    if (!constant_capable) {
        auto errors = c_.diagnostics.error_count();
        auto actual = expression(value, type);
        mismatch(value, type, actual);
        if (!actual || failed_since(errors)) {
            return fail({});
        }
        if (byte_view &&
            (info(value).resolution != sem::Resolution::Function ||
             sem_.functions[info(value).target].qualified_name != "core.string_bytes")) {
            return fail("a ReadSpan<u8> default must call core.string_bytes");
        }
        // none is variant 0 of every Optional.
        if (optional &&
            (info(value).resolution != sem::Resolution::Variant || info(value).target != 0)) {
            return fail(restricted() + " can only default to its empty case, nil or .none");
        }
        default_states_[value.value] = DefaultState::TypedInitializer;
        return true;
    }
    meta::ConstantId result;
    try {
        result = evaluate_constant(value, type);
    } catch (const meta::Failure& failure) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0239",
             failure.what(),
             failure.span,
             failure.trace,
             {field ? "a field default must be a closed compile-time constant, "
                      "nil for a concrete raw pointer, or nil/.none for a concrete Optional"
                    : "a default argument is a compile-time constant: a literal, "
                      "nil, an enum case, a constant struct, a const name or a const call"},
             {}});
    }
    if (!result) {
        return fail({});
    }
    default_states_.erase(value.value);
    info(value).type = c_.metaprogramming[result].type;
    c_.metaprogramming.resolved[value.value] = result;
    return true;
}
void Collector::check_defaults(sem::FunctionId target) {
    for (size_t p = 0; p < sem_.functions[target.value].parameters.size(); ++p) {
        if (default_syntax(target, p)) {
            default_argument(target, p);
        }
    }
}
bool Collector::check_field_default(sem::TypeId type, size_t field) {
    auto definition = sem_.types[type].definition ? sem_.types[type].definition : type;
    if (!sem_.types.record(definition).fields[field].initializer) {
        return true;
    }
    const auto declared = sem_.types.record(definition).fields[field];
    if (sem_.types.record(definition).union_layout) {
        error(declared.initializer, "E0239", "union fields cannot have defaults");
        return false;
    }
    return check_default_value(declared.initializer, declared.type, self_application(definition),
                               sem_.types[definition].parameters, true);
}
bool Collector::match_fields(NodeId call, sem::TypeId type) {
    const auto& fields = sem_.types.record(type).fields;
    auto written = c_.ast.children(call);
    std::vector<NodeId> slots(fields.size());
    size_t last = fields.size();
    if (!written.empty() && node(written.back()).op == TokenKind::LBrace && last) {
        slots[--last] = written.back();
        written = written.first(written.size() - 1);
    }
    size_t next = 0;
    bool omitted = false;
    auto report = [&](NodeId where, std::string message, size_t field) {
        c_.diagnostics.emit({Severity::Error,
                             "E0207",
                             std::move(message),
                             node(where).span,
                             {{fields[field].span, "field declared here"}},
                             {},
                             {}});
        return false;
    };
    for (size_t i = 0; i < last; ++i) {
        if (next < written.size() && name(node(written[next]).name) == fields[i].name) {
            slots[i] = written[next++];
        } else if (fields[i].initializer) {
            omitted = true;
        } else {
            return report(next < written.size() ? written[next] : call,
                          "missing required field '" + fields[i].name + "'", i);
        }
    }
    if (next != written.size()) {
        auto argument = written[next];
        auto label = name(node(argument).name);
        for (size_t i = 0; i < fields.size(); ++i) {
            if (label == fields[i].name) {
                return report(
                    argument,
                    "field '" + label +
                        (slots[i] ? "' is already supplied" : "' is out of declaration order"),
                    i);
            }
        }
        error(argument, "E0207",
              label.empty() ? "struct construction requires field labels"
                            : "unknown field '" + label + "'");
        return false;
    }
    if (omitted) {
        sem_.call_slots[call.value] = std::move(slots);
    } else {
        sem_.call_slots.erase(call.value);
    }
    return true;
}
bool Collector::match_arguments(NodeId call, sem::FunctionId target, size_t offset,
                                const std::string& callee, bool quiet) {
    const auto& function = sem_.functions[target.value];
    auto arguments = c_.ast.children(call);
    std::vector<NodeId> slots(function.parameters.size() - offset);
    size_t last = slots.size();
    if (!arguments.empty() && node(arguments.back()).op == TokenKind::LBrace && last) {
        slots[--last] = arguments.back();
        arguments = arguments.first(arguments.size() - 1);
    }
    auto spelled = [&](size_t argument) { return name(node(arguments[argument]).name); };
    auto expected = [&](size_t slot) -> std::string_view {
        const auto& label = function.parameters[slot + offset].label;
        return label == "_" ? std::string_view{} : std::string_view(label);
    };
    auto report = [&](SourceSpan span, std::string message, std::vector<Label> labels = {}) {
        const auto& declaration = node(function.syntax);
        auto length = static_cast<uint32_t>(name(declaration.name).size());
        labels.push_back(
            {{declaration.span.file, declaration.name_offset, declaration.name_offset + length},
             "'" + callee + "' is declared here"});
        c_.diagnostics.emit(
            {Severity::Error, "E0207", std::move(message), span, std::move(labels), {}, {}});
        return false;
    };
    size_t next = 0;
    bool omitted = false;
    for (size_t slot = 0; slot < last; ++slot) {
        if (next < arguments.size() && spelled(next) == expected(slot)) {
            slots[slot] = arguments[next++];
            continue;
        }
        if (default_syntax(target, slot + offset)) {
            omitted = true;
            continue;
        }
        if (quiet) {
            return false;
        }
        const auto& parameter = function.parameters[slot + offset].name;
        if (next == arguments.size()) {
            return report(node(call).span,
                          "missing argument for parameter '" + parameter + "' of '" + callee + "'");
        }
        for (size_t later = slot + 1; later < last; ++later) {
            if (expected(later) == spelled(next)) {
                return report(node(arguments[next]).span, "missing argument for parameter '" +
                                                              parameter + "' before this argument");
            }
        }
        return report(node(arguments[next]).span,
                      expected(slot).empty()
                          ? std::string("this argument must be unlabeled")
                          : "expected argument label '" + std::string(expected(slot)) + ":'");
    }
    if (next < arguments.size()) {
        if (quiet) {
            return false;
        }
        auto label = spelled(next);
        auto written =
            label.empty() ? std::string("this unlabeled argument") : "argument '" + label + "'";
        for (size_t slot = 0; slot < slots.size(); ++slot) {
            if (expected(slot) != label) {
                continue;
            }
            if (slots[slot]) {
                return report(node(arguments[next]).span, written + " is already supplied",
                              {{node(slots[slot]).span, "supplied here"}});
            }
            for (auto after = slot + 1; after < slots.size(); ++after) {
                if (slots[after]) {
                    return report(node(arguments[next]).span,
                                  written + " must come before '" +
                                      std::string(c_.sources.text(node(slots[after]).span)) + "'",
                                  {{node(slots[after]).span, "the later parameter's argument"}});
                }
            }
        }
        return report(node(arguments[next]).span,
                      label.empty() ? "extra argument in call to '" + callee + "'"
                                    : "'" + callee + "' has no parameter labelled '" + label + "'");
    }
    if (omitted) {
        sem_.call_slots[call.value] = std::move(slots);
    } else {
        sem_.call_slots.erase(call.value);
    }
    return true;
}
}
