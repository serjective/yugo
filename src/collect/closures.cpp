#include "collect.h"
#include <algorithm>
#include <utility>

namespace yugo::detail {
bool Collector::read_only_capture(NodeId id) const {
    while (id && (node(id).kind == NodeKind::Member || node(id).kind == NodeKind::Index)) {
        id = node(id).base();
    }
    return id && sem_.info[id.value].resolution == sem::Resolution::Capture &&
           !sem_.functions[function_.value].mutates_captures();
}
uint32_t Collector::capture_index(Atom atom) const {
    if (!function_ ||
        !(sem_.functions[function_.value].closure ||
          sem_.functions[function_.value].inline_handler) ||
        !sem_.functions[function_.value].owner) {
        return UINT32_MAX;
    }
    const auto& function = sem_.functions[function_.value];
    auto literal = function.inline_handler ? function.inline_handler : function.syntax;
    auto captures = c_.ast.children(node(literal).captures());
    for (uint32_t i = 0; i < captures.size(); ++i) {
        // An effect capture names a handler, not a binding of the body.
        if (node(captures[i]).name == atom && !sem_.evidence.contains(captures[i].value)) {
            return i;
        }
    }
    return UINT32_MAX;
}

bool Collector::incomplete_closure(NodeId id) const {
    if (!id || node(id).kind != NodeKind::Closure) {
        return false;
    }
    if (!node(id).return_type()) {
        return true;
    }
    for (auto parameter : c_.ast.children(id)) {
        if (!node(parameter).annotation()) {
            return true;
        }
    }
    return false;
}

sem::TypeId Collector::closure(NodeId id, sem::TypeId expected) {
    if (auto result = sem_.types.opaque_id(expected); result && incomplete_closure(id)) {
        if (auto contract = sem_.types.callable(expected)) {
            const auto& data = sem_.types.dynamic(contract);
            ClosureContext context;
            context.signature = sem_.types.function(data.callable_signature);
            context.mode = data.call_mode;
            return closure_with(id, {}, &context);
        }
    }
    if (expected && sem_.types[expected].kind == sem::TypeKind::Function &&
        incomplete_closure(id)) {
        ClosureContext context;
        context.signature = sem_.types.function(expected);
        return closure_with(id, expected, &context);
    }
    return closure_with(id, expected, nullptr);
}

bool Collector::value_capture(NodeId capture, sem::RecordType& environment,
                              std::unordered_set<uint32_t>& names) {
    const auto field = node(capture);
    if (!names.insert(field.name.value).second || name(field.name) == "self" ||
        name(field.name) == "_") {
        error(capture, "E0261", "capture names must be distinct and cannot be self or '_'");
    }
    auto type = expression(field.initializer());
    require_owned(field.initializer());
    if (!type || type == builtin(mir::Builtin::Void) || type == builtin(mir::Builtin::Never)) {
        error(capture, "E0261", "a capture requires a storable value");
        return false;
    }
    if ((field.marks & Mutable) && sem_.types.scoped(type)) {
        error(capture, "E0261", "scoped capture descriptors cannot be replaced; omit 'var'");
    }
    environment.fields.push_back({name(field.name), type, bool(field.marks & Mutable), field.span});
    return true;
}
std::unordered_map<uint32_t, sem::Function::OuterBinding> Collector::enclosing_bindings() const {
    std::unordered_map<uint32_t, sem::Function::OuterBinding> result;
    for (const auto& scope : scopes_) {
        for (auto [atom, index] : scope) {
            const auto& local = sem_.functions[function_.value].locals[index];
            result[atom] = {local.span, local.type, local.mutable_local};
        }
    }
    const auto& enclosing = sem_.functions[function_.value];
    if ((enclosing.closure || enclosing.inline_handler) && enclosing.owner) {
        const auto& fields = sem_.types.record(enclosing.owner).fields;
        auto literal = enclosing.inline_handler ? enclosing.inline_handler : enclosing.syntax;
        auto captures = c_.ast.children(node(literal).captures());
        for (size_t i = 0; i < captures.size() && i < fields.size(); ++i) {
            if (!sem_.evidence.contains(captures[i].value)) {
                result[node(captures[i]).name.value] = {node(captures[i]).span, fields[i].type,
                                                        fields[i].mutable_field};
            }
        }
    }
    return result;
}

sem::TypeId Collector::closure_with(NodeId id, sem::TypeId expected,
                                    const ClosureContext* context) {
    // Set by infer_arguments for this literal only, not for literals nested in it.
    bool inferring = std::exchange(closure_inference_, false);
    const auto syntax = node(id);
    // Account before copying lexical diagnostic bindings or generic context.
    // Many independent literals must not multiply a large outer scope without bound.
    size_t entries = 1 + syntax.captures().count + syntax.children.count + generic_context_.size() +
                     sem_.functions[function_.value].constraints.size();
    for (const auto& scope : scopes_) {
        entries += scope.size();
    }
    if (sem_.functions[function_.value].closure) {
        entries += node(sem_.functions[function_.value].syntax).captures().count;
    }
    if (entries > 65536 - closure_entries_) {
        error(id, "E0252", "closure capture, signature and lexical metadata exceed 65536 entries");
        return {};
    }
    closure_entries_ += entries;
    std::vector<sem::Function::Evidence> received;
    if (syntax.effects()) {
        for (auto [effect, entry] : effect_list(syntax.effects())) {
            received.push_back({effect, effect_object(effect),
                                sem_.protocols[effect.value].exclusive ? mir::Convention::Inout
                                                                       : mir::Convention::Borrowing,
                                entry});
        }
    } else if (context) {
        const auto& signature = context->signature;
        for (auto i = signature.parameters.size() - signature.evidence;
             i < signature.parameters.size(); ++i) {
            auto handler = signature.parameters[i];
            received.push_back(
                {sem_.types.dynamic(handler).protocol, handler, signature.convention(i), {}});
        }
    }
    if (context && c_.ast.children(id).size() !=
                       context->signature.parameters.size() - context->signature.evidence) {
        error(
            id, "E0262",
            "this closure takes " + std::to_string(c_.ast.children(id).size()) +
                " parameters, but the expected signature has " +
                std::to_string(context->signature.parameters.size() - context->signature.evidence));
        return {};
    }
    if (!context) {
        for (auto parameter : c_.ast.children(id)) {
            if (!node(parameter).annotation()) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0268",
                     "the type of closure parameter '" + name(node(parameter).name) +
                         "' cannot be inferred here",
                     node(parameter).span,
                     {},
                     {"write the parameter types, as in '(" + name(node(parameter).name) +
                      ": Int)', or pass the closure where a function type or a "
                      "Call/CallMut/CallOnce bound gives them"},
                     {}});
                return {};
            }
        }
    }
    sem::RecordType environment;
    std::unordered_set<uint32_t> names;
    std::vector<sem::Function::CapturedEvidence> captured;
    for (auto capture : c_.ast.children(syntax.captures())) {
        const auto field = node(capture);
        bool effect_capture = field.evidence_capture();
        auto path = effect_capture ? field.annotation() : capture;
        auto spelling = name(effect_capture ? node(path).name : field.name);
        if (field.op == TokenKind::Identifier && node(field.initializer()).kind == NodeKind::Name &&
            column_alias(field.initializer())) {
            // A row alias has no storage to copy or borrow.
            c_.diagnostics.emit({Severity::Error,
                                 "E0362",
                                 "a closure cannot capture '" + spelling +
                                     "', a row of core.FixedColumns: it has no storage of its own",
                                 node(capture).span,
                                 {},
                                 {"copy the row first (`let row = " + spelling +
                                  "`) and capture the copy, or capture the fields it needs"},
                                 {}});
            return {};
        }
        if (field.op == TokenKind::Identifier && node(field.initializer()).kind == NodeKind::Name &&
            !value_binding(field.name) &&
            (sem_.global_names.empty() || !named_global(spelling, capture))) {
            effect_capture = true;
        }
        if (effect_capture && spelling == "region" &&
            !protocol_names_.contains(lookup_key(spelling, capture))) {
            if (std::any_of(captured.begin(), captured.end(),
                            [](const auto& entry) { return entry.region; })) {
                error(capture, "E0701", "duplicate capture 'region'");
                return {};
            }
            const auto* scope = region_for(capture);
            if (!scope) {
                return {};
            }
            sem_.evidence[capture.value] = {scope->source};
            sem::Function::CapturedEvidence entry;
            entry.handler = scope->handler;
            entry.field = static_cast<uint32_t>(environment.fields.size());
            entry.region = true;
            captured.push_back(entry);
            environment.fields.push_back({"$evidence.region", scope->handler, false, field.span});
            continue;
        }
        if (effect_capture) {
            auto found = protocol_names_.find(lookup_key(spelling, capture));
            if (found == protocol_names_.end() || !sem_.protocols[found->second.value].effect) {
                if (effect_variable_misuse(capture, effect_capture ? node(path).name : field.name,
                                           "a closure cannot capture it")) {
                    return {};
                }
                auto problem = not_an_effect(path, spelling);
                if (!field.evidence_capture() && problem == "unknown effect '" + spelling + "'") {
                    problem = "'" + spelling + "' names no binding or effect in scope";
                }
                error(capture, "E0701", problem);
                return {};
            }
            auto effect = found->second;
            const auto& protocol = sem_.protocols[effect.value];
            visible(protocol.syntax, capture);
            if (marker_effect(effect)) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0850",
                     "'" + spelling + "' is a marker effect and cannot be captured",
                     node(capture).span,
                     {},
                     {"a callback that needs it declares 'uses " + spelling +
                      "' in its type, and only calls that accept such a callback take it"},
                     {}});
                return {};
            }
            if (std::any_of(captured.begin(), captured.end(),
                            [&](const auto& entry) { return entry.effect == effect; })) {
                error(capture, "E0701", "duplicate effect capture '" + spelling + "'");
                return {};
            }
            const auto* scope = evidence_for(effect, capture);
            if (!scope) {
                return {};
            }
            // A function that uses a suspending effect forwards its requests: there is no
            // handler to capture, only a provide's.
            if (protocol.suspending && !scope->handler) {
                error(capture, "E0717",
                      "a closure cannot use the suspending effect '" + spelling +
                          "' that this function forwards; capture it inside a 'provide'");
                return {};
            }
            bool writable = protocol.exclusive;
            if (writable && !scope->writable) {
                error(capture, "E0706",
                      "'" + spelling +
                          "' has mutating operations; the handler in scope is "
                          "read-only here");
                return {};
            }
            sem_.evidence[capture.value] = {scope->source};
            captured.push_back({effect, scope->handler,
                                static_cast<uint32_t>(environment.fields.size()), writable});
            environment.fields.push_back({"$evidence." + protocol.name,
                                          sem_.types.pointer(scope->handler, writable, true), false,
                                          field.span});
            continue;
        }
        if (!value_capture(capture, environment, names)) {
            return {};
        }
    }
    sem::Function lifted;
    lifted.syntax = id;
    lifted.span = syntax.span;
    lifted.callback_call = std::exchange(callback_call_, NodeId{});
    lifted.name = c_.atoms.intern("closure");
    auto ordinal = std::to_string(closure_ordinal(function_, id));
    lifted.qualified_name = sem_.functions[function_.value].qualified_name + ".closure" + ordinal;
    lifted.symbol = stable_symbol(
        lifted.qualified_name, "closure:" + sem_.functions[function_.value].symbol + ":" + ordinal);
    // A literal in a staged expansion (or in a closure lifted from one) has a concrete
    // enclosing body: the closure is concrete too, and expand() checks its body while the
    // expansion's substitutions apply.
    auto expansion = sem_.functions[function_.value].expansion_origin;
    lifted.expansion_origin = expansion;
    if (!expansion) {
        lifted.generics = generic_context_;
    }
    lifted.constraints = sem_.functions[function_.value].constraints;
    lifted.cpu_features = sem_.functions[function_.value].cpu_features;
    lifted.closure = true;
    for (const auto& entry : received) {
        if (std::any_of(captured.begin(), captured.end(), [&](const auto& capture) {
                return !capture.region && capture.effect == entry.effect;
            })) {
            error(entry.syntax ? entry.syntax : id, "E0701",
                  "'" + sem_.protocols[entry.effect.value].name +
                      "' is both captured and received; keep one");
        }
    }
    lifted.evidence = received;
    lifted.captured_evidence = std::move(captured);
    lifted.lexical_self = self_type_;
    lifted.unsafe =
        (syntax.modifiers & Unsafe) ||
        (!(syntax.modifiers & Safe) &&
         (context ? context->signature.unsafe
                  : c_.source_modules[source_module(id).value].default_safety == Safety::Unsafe));
    lifted.outer_bindings = enclosing_bindings();
    auto mode = syntax.modifiers & Consuming  ? cfg::CallMode::Consuming
                : syntax.modifiers & Mutating ? cfg::CallMode::Mutating
                : context                     ? context->mode
                                              : cfg::CallMode::Read;
    lifted.thin_closure = expected && sem_.types[expected].kind == sem::TypeKind::Function;
    if (lifted.thin_closure && (!environment.fields.empty() || mode != cfg::CallMode::Read)) {
        error(id, "E0262", "a thin function pointer requires an empty, read-only capture list");
        return {};
    }
    auto definition = sem_.types.record(lifted.qualified_name);
    sem_.types[definition].declaration = id;
    sem_.types[definition].origin = syntax.span;
    sem_.types[definition].parameters = lifted.generics;
    sem_.types.record(definition) = std::move(environment);
    auto type = self_application(definition);
    if (!lifted.thin_closure) {
        lifted.owner = type;
        lifted.parameters.push_back({"self", "_", type,
                                     mode == cfg::CallMode::Consuming ? mir::Convention::Owned
                                     : mode == cfg::CallMode::Mutating
                                         ? mir::Convention::Inout
                                         : mir::Convention::Borrowing});
    }
    size_t parameter_index = 0;
    for (auto parameter : c_.ast.children(id)) {
        const auto input = node(parameter);
        if (names.contains(input.name.value) || name(input.name) == "self") {
            error(parameter, "E0261", "a closure parameter cannot shadow a capture or self");
        }
        auto index = parameter_index++;
        if (context && !input.annotation()) {
            lifted.parameters.push_back({name(input.name), "_",
                                         context->signature.parameters.at(index),
                                         context->signature.convention(index)});
            continue;
        }
        auto type = resolve_type(input.annotation());
        if (type == builtin(mir::Builtin::Void) || type == builtin(mir::Builtin::Never)) {
            error(parameter, "E0262", "a parameter cannot have type Void or Never");
        }
        lifted.parameters.push_back({name(input.name), "_", type,
                                     input.modifiers & Inout       ? mir::Convention::Inout
                                     : input.modifiers & Out       ? mir::Convention::Out
                                     : input.modifiers & Borrowing ? mir::Convention::Borrowing
                                                                   : mir::Convention::Owned});
        if (lifted.parameters.back().convention == mir::Convention::Owned && type &&
            !sem_.types.movable(type)) {
            immovable_input(parameter, type);
        }
    }
    bool partial = context && !context->result_holes.empty() && !syntax.return_type();
    bool infer = !syntax.return_type() && (!context || !context->signature.result || partial);
    lifted.result = context && !syntax.return_type() ? context->signature.result
                    : infer                          ? sem::TypeId{}
                                                     : resolve_type(syntax.return_type());
    auto target = sem::FunctionId{static_cast<uint32_t>(sem_.functions.size())};
    if ((syntax.modifiers & Async) && !async_closure(id, lifted, target)) {
        return {};
    }
    sem_.functions.push_back(std::move(lifted));
    if (sem_.functions[target.value].async) {
        conform_frame(target);
    }
    if (infer) {
        auto [errors, silenced] = infer_closure_result(target, context);
        if (!sem_.functions[target.value].result) {
            eager_errors_ -= errors;
            eager_silenced_ -= silenced;
            return {};
        }
    }
    return finish_closure(id, expected, target, definition, type, context, inferring);
}

// Call and CallMut frames borrow their closure; CallOnce frames own the environment.
// Frame size is known only for the literal closure type, so it has no function type.
bool Collector::async_closure(NodeId id, sem::Function& lifted, sem::FunctionId target) {
    const auto syntax = node(id);
    auto reject = [&](std::string message) {
        error(id, "E0263", std::move(message));
        return false;
    };
    if (lifted.thin_closure) {
        return reject("an async closure cannot be a function value; its frame size is known "
                      "only to calls of the literal's own type");
    }
    if (!syntax.return_type()) {
        return reject("an async closure writes its result type, as in "
                      "'{ [] async () -> Int in ... }'");
    }
    if (syntax.borrow_sources().count || (syntax.marks & EmptyDependencies) ||
        sem_.types.scoped(lifted.result)) {
        return reject("an async result must be an owned value; views cannot outlive a suspension");
    }
    for (size_t i = 1; i < lifted.parameters.size(); ++i) {
        const auto& parameter = lifted.parameters[i];
        if (parameter.convention != mir::Convention::Owned &&
            cfg::addressable_views(sem_.types, parameter.type)) {
            return reject("an async closure cannot borrow an aggregate of views; pass it by value");
        }
    }
    lifted.async = true;
    lifted.output = lifted.result;
    declare_frame(lifted, id, target);
    return true;
}

std::pair<size_t, size_t> Collector::infer_closure_result(sem::FunctionId target,
                                                          const ClosureContext* context) {
    auto errors = c_.diagnostics.error_count();
    auto silenced = silenced_;
    auto outer_generics = generic_context_;
    {
        BodyState saved(*this);
        auto previous = std::exchange(inferring_result_, target);
        WrapperResultInference partial;
        partial.function = target;
        if (context) {
            partial.holes = context->result_holes;
        }
        auto previous_wrapper =
            std::exchange(wrapper_result_, partial.holes.empty() ? nullptr : &partial);
        try {
            check_body(target);
            if (infers_wrapper_result()) {
                auto& function = sem_.functions[target.value];
                function.result = resolved_result_type(function.result);
                if (result_holes(function.result) || partial.exhausted) {
                    if (c_.diagnostics.error_count() == errors) {
                        c_.diagnostics.emit(
                            {Severity::Error,
                             "E0269",
                             "the closure's Optional/Result payload type cannot be inferred",
                             node(function.syntax).span,
                             {},
                             {"write the closure result type or the generic payload argument; "
                              "a case without that payload supplies no type evidence"},
                             {}});
                    }
                    function.result = {};
                } else {
                    // Nullary cases and early branches were checked before later evidence.
                    // Complete their node types once, without replaying the body.
                    for (auto expression : partial.expressions) {
                        info(expression).type = resolved_result_type(info(expression).type);
                    }
                }
            }
        } catch (...) {
            inferring_result_ = previous;
            wrapper_result_ = previous_wrapper;
            throw;
        }
        inferring_result_ = previous;
        wrapper_result_ = previous_wrapper;
    }
    // An inferred result may not name an extent of the closure's own body (E0294).
    if (sem_.types.has_brands() && sem_.functions[target.value].result) {
        auto saved = std::exchange(generic_context_, std::move(outer_generics));
        if (escaped_brand(sem_.functions[target.value].syntax, sem_.functions[target.value].result,
                          "the closure's result")) {
            sem_.functions[target.value].result = {};
        }
        generic_context_ = std::move(saved);
    }
    std::pair<size_t, size_t> added{c_.diagnostics.error_count() - errors, silenced_ - silenced};
    eager_errors_ += added.first;
    eager_silenced_ += added.second;
    return added;
}

bool Collector::closure_dependencies(NodeId id, sem::FunctionId target,
                                     const ClosureContext* context) {
    const auto syntax = node(id);
    auto& lifted = sem_.functions[target.value];
    auto mode = lifted.closure_mode();
    bool scoped_result = sem_.types.scoped(lifted.result);
    bool declared_dependencies =
        syntax.borrow_sources().count || (syntax.marks & EmptyDependencies);
    if (scoped_result && !declared_dependencies && !syntax.return_type() &&
        (!context || !context->signature.result || !context->result_holes.empty())) {
        c_.diagnostics.emit({Severity::Error,
                             "E0269",
                             "this closure returns a view, whose dependencies cannot be inferred",
                             syntax.span,
                             {},
                             {"write the result type with its dependencies, as in "
                              "'(n: borrowing Int) -> Ref<Int> from n'"},
                             {}});
        return false;
    }
    if (context && !declared_dependencies) {
        const auto& signature = context->signature;
        auto concrete = signature;
        concrete.result = lifted.result;
        cfg::specialize_function_contract(sem_.types, concrete);
        lifted.borrow_contract = concrete.borrow_contract;
        if (!lifted.thin_closure) {
            lifted.borrow_contract = lifted.borrow_contract.shifted(1);
            if (concrete.borrows_environment) {
                lifted.borrow_contract = lifted.borrow_contract.with_input(0);
            }
        }
        declared_dependencies = scoped_result;
    }
    if (scoped_result != declared_dependencies) {
        error(id, "E0217",
              scoped_result ? "a scoped closure result requires 'from' dependencies"
                            : "'from' is only valid on a scoped result");
    }
    DependencyInput input = [&](NodeId source) -> std::optional<cfg::BorrowSource> {
        auto found = std::find_if(lifted.parameters.begin(), lifted.parameters.end(),
                                  [&](const auto& p) { return p.name == name(node(source).name); });
        if (found == lifted.parameters.end()) {
            error(source, "E0217", "a 'from' dependency must name a parameter or self");
            return std::nullopt;
        }
        auto index = static_cast<uint32_t>(found - lifted.parameters.begin());
        bool raw = lifted.unsafe && sem_.types[found->type].kind == sem::TypeKind::Pointer;
        if ((index == 0 && !lifted.thin_closure && mode == cfg::CallMode::Consuming) ||
            (found->convention == mir::Convention::Owned && !sem_.types.scoped(found->type) &&
             !raw)) {
            error(source, "E0217",
                  "a result cannot borrow from consumed environment or owned input storage");
        }
        if (!lifted.thin_closure && index == 0 && node(source).dependency_path().count) {
            error(source, "E0262", "a callable environment dependency must name the whole self");
            return std::nullopt;
        }
        return dependency_source(id, source, index, found->type, "E0217");
    };
    if (context && !syntax.borrow_sources().count && !(syntax.marks & EmptyDependencies)) {
    } else if (syntax.marks & EmptyDependencies) {
        lifted.borrow_contract.independent = true;
    } else if (labelled_dependencies(syntax.borrow_sources())) {
        std::vector<std::string> names;
        for (const auto& parameter : lifted.parameters) {
            names.push_back(parameter.name);
        }
        lifted.borrow_contract =
            labelled_contract(id, lifted.result, syntax.borrow_sources(), input, names, "E0217");
        if (!lifted.thin_closure && lifted.borrow_contract.contains(0) &&
            !lifted.borrow_contract.everywhere(0)) {
            error(id, "E0262", "'self' must be a dependency of every result component");
        }
    } else {
        for (auto source : c_.ast.children(syntax.borrow_sources())) {
            auto index = input(source);
            if (!index) {
                continue;
            }
            if (lifted.borrow_contract.contains(*index)) {
                error(source, "E0217", "duplicate 'from' dependency");
            }
            lifted.borrow_contract.sources.push_back(*index);
            std::sort(lifted.borrow_contract.sources.begin(), lifted.borrow_contract.sources.end());
        }
    }
    for (auto input : lifted.borrow_contract.sources) {
        if (!lifted.borrow_contract.referents_only(input) &&
            sem_.types.view_iterator(
                cfg::borrow_source_type(sem_.types, lifted.parameters[input.input].type, input))) {
            auto& referents = lifted.borrow_contract.referent_sources;
            referents.insert(std::lower_bound(referents.begin(), referents.end(), input), input);
            std::erase(lifted.borrow_contract.lending_sources, input);
        } else if (!lifted.borrow_contract.referents_only(input) &&
                   !lifted.borrow_contract.lends_storage(input) &&
                   sem_.types.scoped_protocol_parameter(cfg::borrow_source_type(
                       sem_.types, lifted.parameters[input.input].type, input))) {
            auto& lending = lifted.borrow_contract.lending_sources;
            lending.insert(std::lower_bound(lending.begin(), lending.end(), input), input);
        }
    }
    return true;
}
sem::TypeId Collector::finish_closure(NodeId id, sem::TypeId expected, sem::FunctionId target,
                                      sem::TypeId definition, sem::TypeId type,
                                      const ClosureContext* context, bool inferring) {
    auto& lifted = sem_.functions[target.value];
    auto mode = lifted.closure_mode();
    // An async closure's frame keeps the contract declare_frame gave it: each input it holds.
    if (!lifted.async && !closure_dependencies(id, target, context)) {
        return {};
    }
    sem::FunctionType call_signature;
    call_signature.result = lifted.result;
    call_signature.unsafe = lifted.unsafe;
    auto offset = lifted.thin_closure ? 0u : 1u;
    for (size_t i = offset; i < lifted.parameters.size(); ++i) {
        call_signature.parameters.push_back(lifted.parameters[i].type);
        call_signature.conventions.push_back(lifted.parameters[i].convention);
    }
    for (const auto& entry : lifted.evidence) {
        call_signature.parameters.push_back(entry.type);
        call_signature.conventions.push_back(entry.convention);
        ++call_signature.evidence;
    }
    call_signature.borrow_contract = lifted.borrow_contract;
    if (offset) {
        call_signature.borrows_environment = lifted.borrow_contract.contains(0);
        call_signature.borrow_contract = lifted.borrow_contract.without_input(0, true);
    }
    if (!cfg::function_contract_valid(sem_.types, call_signature, true)) {
        error(id, "E0262", "invalid closure parameter conventions or result dependencies");
    }
    sem::DynamicType contract;
    contract.call_mode = mode;
    contract.protocol_name = mode == cfg::CallMode::Consuming  ? "CallOnce"
                             : mode == cfg::CallMode::Mutating ? "CallMut"
                                                               : "Call";
    contract.callable_signature = sem_.types.function(std::move(call_signature));
    auto callable = sem_.types.dynamic(std::move(contract));
    sem_.types.record(definition).callable = callable;
    sem_.types.record(type).callable = callable;
    sem_.types.record(definition).closure = target;
    sem_.types.record(type).closure = target;
    if (lifted.thin_closure) {
        auto arguments = sem_.types[type].arguments;
        sem::FunctionType signature;
        signature.result = lifted.result;
        signature.unsafe = lifted.unsafe;
        signature.borrow_contract = lifted.borrow_contract;
        for (const auto& p : lifted.parameters) {
            signature.parameters.push_back(p.type);
            signature.conventions.push_back(p.convention);
        }
        for (const auto& entry : lifted.evidence) {
            signature.parameters.push_back(entry.type);
            signature.conventions.push_back(entry.convention);
            ++signature.evidence;
        }
        type = sem_.types.function(std::move(signature));
        if (!inferring) {
            mismatch(id, expected, type);
        }
        info(id).resolution = sem::Resolution::FunctionValue;
        info(id).target = target.value;
        info(id).arguments = arguments;
        sem_.functions[function_.value].calls.push_back(id);
    } else {
        info(id).resolution = sem::Resolution::Closure;
    }
    return info(id).type = type;
}

Diagnostic Collector::missing_capture(const sem::Function& closure, const Node& use,
                                      const sem::Function::OuterBinding& outer) {
    auto spelling = name(use.name);
    Diagnostic diagnostic{Severity::Error,
                          "E0261",
                          "enclosing local requires an explicit capture",
                          use.span,
                          {{outer.span, "enclosing binding"}},
                          {},
                          {}};
    auto literal = node(closure.inline_handler ? closure.inline_handler : closure.syntax);
    const auto& text = c_.sources.file(literal.span.file).text;
    auto bracket = text.find('[', literal.span.begin);
    if ((literal.kind != NodeKind::Closure && literal.kind != NodeKind::Handler) ||
        bracket == std::string::npos || bracket >= literal.span.end) {
        diagnostic.notes.push_back("add a capture: [" + spelling + "], [borrow " + spelling +
                                   "], [inout " + spelling + "] or [consume " + spelling + "]");
        return diagnostic;
    }
    auto offset = static_cast<uint32_t>(bracket + 1);
    bool empty = literal.captures().count == 0;
    uint8_t group = 0;
    auto offer = [&](const std::string& capture, bool applicable) {
        diagnostic.fixes.push_back({{literal.span.file, offset, offset},
                                    empty ? capture : capture + ", ",
                                    applicable,
                                    group++});
    };
    bool copyable = outer.type && sem_.types.copyable(outer.type);
    if (copyable && !outer.mutable_binding && !sem_.types.scoped(outer.type)) {
        diagnostic.notes.push_back("capture a copy: [" + spelling + "]");
        offer(spelling, true);
        return diagnostic;
    }
    diagnostic.notes.push_back(copyable ? "capture a copy [" + spelling +
                                              "] or a reference [borrow " + spelling + "]"
                                        : "move it in [consume " + spelling +
                                              "] or capture a reference [borrow " + spelling + "]");
    offer(copyable ? spelling : "consume " + spelling, false);
    offer("borrow " + spelling, false);
    if (outer.mutable_binding) {
        diagnostic.notes.push_back("or capture it mutably: [inout " + spelling + "]");
        offer("inout " + spelling, false);
    }
    return diagnostic;
}

void Collector::closure_capture_bindings() {
    auto& function = sem_.functions[function_.value];
    if (!function.closure || function.closure_mode() != cfg::CallMode::Consuming) {
        return;
    }
    const auto fields = sem_.types.record(function.owner).fields;
    const auto captures = c_.ast.children(node(function.syntax).captures());
    for (size_t i = 0; i < fields.size(); ++i) {
        // An evidence capture has no source name; its field names the effect.
        auto atom = sem_.evidence.contains(captures[i].value) ? c_.atoms.intern(fields[i].name)
                                                              : node(captures[i]).name;
        auto local = add_local(captures[i], atom, fields[i].type, fields[i].mutable_field);
        function.capture_locals.push_back(local);
    }
}

sem::TypeId Collector::closure_call(NodeId id, sem::TypeId callable) {
    auto target = sem_.types.record(callable).closure;
    if (!target) {
        return {};
    }
    const auto& function = sem_.functions[target.value];
    auto receiver = node(id).callee();
    auto mode = function.parameters.front().convention;
    if (mode == mir::Convention::Owned) {
        if (node(receiver).kind != NodeKind::Unary || node(receiver).op != TokenKind::Consume) {
            error(receiver, "E0262", "a consuming closure is invoked as '(consume callback)(...)'");
        }
    } else if (mode == mir::Convention::Inout && !info(receiver).place) {
        error(receiver, "E0216",
              "a mutating closure requires named mutable storage; bind it first");
    } else if (mode == mir::Convention::Inout && !info(receiver).writable) {
        error(receiver, "E0206", "a mutating closure requires exclusive mutable storage");
    }
    if (mode == mir::Convention::Inout) {
        mark_written(receiver);
    }
    auto substitutions = sem_.types.environment(callable);
    auto arguments = c_.ast.children(id);
    if (arguments.size() + 1 != function.parameters.size()) {
        error(id, "E0207", "closure argument count does not match its signature");
        return {};
    }
    if (function.unsafe) {
        require_unsafe(id);
    }
    for (size_t i = 0; i < arguments.size(); ++i) {
        auto parameter = function.parameters[i + 1];
        auto value = node(arguments[i]).operand();
        if (node(arguments[i]).name) {
            error(arguments[i], "E0207", "closure arguments are unlabeled");
        }
        if (parameter.convention == mir::Convention::Out && !(value = out_argument(value))) {
            continue;
        }
        if (parameter.convention == mir::Convention::Inout) {
            if (node(value).kind != NodeKind::Unary || node(value).op != TokenKind::Amp) {
                error(value, "E0207", "pass an inout argument using '&'");
                continue;
            }
            value = node(value).operand();
        }
        auto expected = sem_.types.substitute(parameter.type, substitutions);
        mismatch(value, expected, expression(value, expected));
        if (parameter.convention == mir::Convention::Owned) {
            require_owned(value);
        } else if (parameter.convention == mir::Convention::Inout && !info(value).place) {
            if (!exclusive_column_row(value, "an inout argument")) {
                error(value, "E0216", "an inout argument requires named mutable storage");
            }
        } else if (parameter.convention == mir::Convention::Inout && !info(value).writable) {
            error(value, "E0206", "an inout argument requires mutable storage");
        }
        if (parameter.convention == mir::Convention::Inout) {
            mark_written(value);
        } else if (parameter.convention == mir::Convention::Out) {
            out_target(value);
        }
    }
    std::vector<std::pair<sem::TypeId, mir::Convention>> handlers;
    for (const auto& entry : function.evidence) {
        handlers.emplace_back(entry.type, entry.convention);
    }
    if (!effect_arguments(id, handlers)) {
        return {};
    }
    info(id).resolution = sem::Resolution::Function;
    info(id).target = target.value;
    info(id).receiver = receiver;
    info(id).arguments = sem_.types[callable].arguments;
    sem_.functions[function_.value].calls.push_back(id);
    return info(id).type = sem_.types.substitute(function.result, substitutions);
}
}

namespace yugo::sem {
TypeId Types::callable(TypeId type) {
    if (!valid(type)) {
        return {};
    }
    const auto& metadata = (*this)[type];
    if (metadata.kind == TypeKind::Record) {
        return record(type).callable;
    }
    if (metadata.kind == TypeKind::Parameter) {
        return parameter(std::get<ParameterId>(metadata.data)).callable;
    }
    if (metadata.kind == TypeKind::Dynamic) {
        return dynamic(type).callable_signature ? type : TypeId{};
    }
    if (metadata.kind == TypeKind::Function) {
        DynamicType contract;
        contract.protocol_name = "Call";
        contract.callable_signature = type;
        contract.call_mode = cfg::CallMode::Read;
        return dynamic(std::move(contract));
    }
    return {};
}
bool Types::satisfies_callable(TypeId type, TypeId contract) {
    auto actual = callable(type);
    if (!actual || !contract) {
        return false;
    }
    auto source = dynamic(actual), target = dynamic(contract);
    return source.callable_signature == target.callable_signature &&
           source.call_mode <= target.call_mode &&
           (target.call_mode != cfg::CallMode::Consuming ||
            !function(source.callable_signature).borrows_environment);
}
}

namespace yugo::detail {
sem::TypeId Collector::resolve_callable(NodeId id) {
    auto syntax = node(id);
    auto spelling =
        name((syntax.kind == NodeKind::DynamicType || syntax.kind == NodeKind::OpaqueResult)
                 ? node(syntax.dynamic_protocol()).name
                 : syntax.name);
    auto arguments = c_.ast.children(id);
    if (arguments.size() != 1) {
        error(id, "E0262", "a callable contract requires one explicit function signature");
        return {};
    }
    bool previous = callable_signature_;
    callable_signature_ = true;
    auto signature = resolve_type(arguments[0]);
    callable_signature_ = previous;
    if (!signature || sem_.types[signature].kind != sem::TypeKind::Function) {
        error(id, "E0262", "a callable contract requires a function signature");
        return {};
    }
    sem::DynamicType contract;
    contract.protocol_name = spelling;
    contract.callable_signature = signature;
    contract.call_mode = spelling == "Call"      ? cfg::CallMode::Read
                         : spelling == "CallMut" ? cfg::CallMode::Mutating
                                                 : cfg::CallMode::Consuming;
    if (contract.call_mode == cfg::CallMode::Consuming &&
        sem_.types.function(signature).borrows_environment) {
        error(id, "E0262", "a consuming callback cannot return a view 'from self'");
    }
    std::unordered_set<uint32_t> seen;
    if (syntax.kind == NodeKind::OpaqueResult) {
        return sem_.types.dynamic(std::move(contract));
    }
    for (auto capability : c_.ast.children(syntax.constraints)) {
        auto value = name(node(capability).name);
        if (!seen.insert(node(capability).name.value).second ||
            (value != "Send" && value != "Sync")) {
            error(capability, "E0262",
                  "a callable interface permits distinct Send/Sync capabilities");
        }
        contract.send |= value == "Send";
        contract.sync |= value == "Sync";
    }
    return sem_.types.dynamic(std::move(contract));
}
void Collector::check_callable_constraints(const std::vector<sem::ParameterId>& parameters,
                                           const std::vector<sem::Argument>& arguments,
                                           NodeId where) {
    if (parameters.size() != arguments.size()) {
        return;
    }
    sem::Substitution substitutions;
    for (size_t i = 0; i < parameters.size(); ++i) {
        substitutions[parameters[i].value] = arguments[i];
    }
    for (size_t i = 0; i < parameters.size(); ++i) {
        auto contract = sem_.types.parameter(parameters[i]).callable;
        if (contract && !sem_.types.satisfies_callable(
                            arguments[i].type, sem_.types.substitute(contract, substitutions))) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0262",
                 "callback does not satisfy its signature and invocation mode",
                 node(where).span,
                 {{node(sem_.types.parameter(parameters[i]).syntax).span, "callable requirement"}},
                 {},
                 {}});
        }
    }
}
sem::TypeId Collector::callable_call(NodeId id, sem::TypeId receiver_type, sem::TypeId contract) {
    auto data = sem_.types.dynamic(contract);
    const auto signature = sem_.types.function(data.callable_signature);
    auto receiver = node(id).callee();
    auto mode = cfg::call_convention(data.call_mode);
    if (mode == mir::Convention::Owned) {
        if (node(receiver).kind != NodeKind::Unary || node(receiver).op != TokenKind::Consume) {
            error(receiver, "E0262",
                  "a consuming callback is invoked as '(consume callback)(...)'");
        }
        if (sem_.types[receiver_type].kind == sem::TypeKind::Dynamic) {
            error(receiver, "E0262",
                  "an erased one-shot callback requires a consumed Unique owner");
        }
    } else if (mode == mir::Convention::Inout && !info(receiver).place) {
        error(receiver, "E0216", "a mutating callback requires named mutable storage");
    } else if (mode == mir::Convention::Inout && !info(receiver).writable) {
        error(receiver, "E0206", "a mutating callback requires exclusive mutable storage");
    }
    if (mode == mir::Convention::Inout) {
        mark_written(receiver);
    }
    const auto arguments = c_.ast.children(id);
    if (arguments.size() != signature.parameters.size() - signature.evidence) {
        error(id, "E0207", "callback arguments do not match its declared signature");
        return {};
    }
    if (signature.unsafe) {
        require_unsafe(id);
    }
    for (size_t i = 0; i < arguments.size(); ++i) {
        auto value = node(arguments[i]).operand();
        auto convention = signature.convention(i);
        if (node(arguments[i]).name) {
            error(arguments[i], "E0207", "callback arguments are unlabeled");
        }
        if (convention == mir::Convention::Out && !(value = out_argument(value))) {
            continue;
        }
        if (convention == mir::Convention::Inout) {
            if (node(value).kind != NodeKind::Unary || node(value).op != TokenKind::Amp) {
                error(value, "E0207", "pass an inout argument using '&'");
                continue;
            }
            value = node(value).operand();
        }
        if (convention == mir::Convention::Inout) {
            mismatch(value, signature.parameters[i], expression(value, signature.parameters[i]));
        } else {
            value_mismatch(value, signature.parameters[i],
                           expression(value, signature.parameters[i]));
        }
        if (convention == mir::Convention::Owned) {
            require_owned(value);
        } else if (convention == mir::Convention::Inout && !info(value).place) {
            error(value, "E0216", "an inout callback argument requires named mutable storage");
        } else if (convention == mir::Convention::Inout && !info(value).writable) {
            error(value, "E0206", "an inout callback argument requires mutable storage");
        }
        if (convention == mir::Convention::Inout) {
            mark_written(value);
        } else if (convention == mir::Convention::Out) {
            out_target(value);
        }
    }
    if (!effect_arguments(id, evidence_parameters(signature), signature.row)) {
        return {};
    }
    info(id).resolution = sem::Resolution::CallableCall;
    info(id).receiver = receiver;
    info(id).callable_contract = contract;
    sem_.functions[function_.value].callable_calls.push_back(id);
    return info(id).type = signature.result;
}
}
