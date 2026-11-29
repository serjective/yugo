#include "collect.h"
#include <algorithm>

namespace yugo::detail {
std::pair<sem::TypeId, sem::TypeId>
Collector::suspend_types(sem::ProtocolId effect, const std::vector<sem::TypeId>& bindings) {
    std::string key = std::to_string(effect.value);
    for (auto binding : bindings) {
        key += ":" + std::to_string(binding.value);
    }
    if (auto found = suspend_types_.find(key); found != suspend_types_.end()) {
        return found->second;
    }
    for (auto member : c_.ast.children(sem_.protocols[effect.value].syntax)) {
        if (node(member).kind == NodeKind::Function) {
            signature(member, sem_.protocols[effect.value].self, effect);
        }
    }
    const auto& protocol = sem_.protocols[effect.value];
    sem::Substitution self;
    std::string arguments_name;
    if (!protocol.primary.empty()) {
        sem::DynamicType erased;
        erased.protocol = effect;
        erased.protocol_name = protocol.name;
        for (size_t i = 0; i < protocol.primary.size() && i < bindings.size(); ++i) {
            erased.bindings.push_back({protocol.primary[i], bindings[i]});
            arguments_name += (i ? ", " : "<") + sem_.types[bindings[i]].name;
        }
        arguments_name += ">";
        auto formal = std::get<sem::ParameterId>(sem_.types[protocol.self].data);
        self[formal.value] = {sem_.types.dynamic(std::move(erased)), {}};
    }
    auto request = sem_.types.enumeration(protocol.name + ".Request" + arguments_name);
    auto answer = sem_.types.enumeration(protocol.name + ".Answer" + arguments_name);
    std::vector<sem::Variant> requests, answers;
    bool request_copyable = true, answer_copyable = true;
    for (auto requirement : sem_.protocols[effect.value].requirements) {
        const auto& operation = sem_.functions[requirement.value];
        std::vector<sem::TypeId> arguments;
        for (size_t i = 1; i < operation.parameters.size(); ++i) {
            arguments.push_back(sem_.types.substitute(operation.parameters[i].type, self));
            request_copyable &= sem_.types.copyable(arguments.back());
        }
        auto returned = sem_.types.substitute(operation.result, self);
        auto result = returned == sem::builtin(mir::Builtin::Void) ? sem_.types.tuple({})
                                                                   : sem_.types.tuple({returned});
        answer_copyable &= sem_.types.copyable(result);
        requests.push_back({name(operation.name), sem_.types.tuple(arguments), operation.span});
        answers.push_back({name(operation.name), result, operation.span});
    }
    sem_.types.enumeration(request).variants = std::move(requests);
    sem_.types.enumeration(request).noncopyable = !request_copyable;
    sem_.types.enumeration(answer).variants = std::move(answers);
    sem_.types.enumeration(answer).noncopyable = !answer_copyable;
    return suspend_types_[key] = {request, answer};
}

void Collector::declare_requesting(sem::Function& function, NodeId id, sem::FunctionId self) {
    auto syntax = node(id);
    auto effect = function.requests;
    auto reject = [&](std::string message, std::string note = {}) {
        std::vector<std::string> notes;
        if (!note.empty()) {
            notes.push_back(std::move(note));
        }
        c_.diagnostics.emit(
            {Severity::Error, "E0717", std::move(message), syntax.span, {}, std::move(notes), {}});
        function.requests = {};
    };
    if (function.requirement || function.external || function.exported || function.const_function) {
        reject("protocol requirements, C-linked and const functions cannot use a suspending "
               "effect");
        return;
    }
    if (name(syntax.name) == "main" && !function.owner) {
        reject("main cannot use a suspending effect; install a handler with 'provide'");
        return;
    }
    auto declared = function.generator                    ? function.element
                    : function.async || function.yielding ? function.output
                                                          : function.result;
    if (syntax.borrow_sources().count || (syntax.marks & EmptyDependencies) ||
        sem_.types.scoped(declared)) {
        reject("a function that uses a suspending effect returns an owned value; views cannot "
               "outlive a suspension");
        return;
    }
    for (const auto& parameter : function.parameters) {
        if (parameter.convention != mir::Convention::Owned &&
            cfg::addressable_views(sem_.types, parameter.type)) {
            reject("a function that uses a suspending effect cannot borrow an aggregate of views",
                   "pass it by value");
            return;
        }
    }
    if (!step_contract(id) || (function.async && !future_contract(id))) {
        function.requests = {};
        return;
    }
    auto [request, answer] = suspend_types(effect, function.request_bindings);
    function.requesting = true;
    function.request = request;
    function.answer = answer;
    if (function.async || function.generator || function.yielding) {
        return;
    }
    function.element = request;
    function.output = function.result;
    declare_frame(function, id, self);
}

std::optional<sem::TypeId> Collector::suspending_perform(NodeId id, sem::ProtocolId effect) {
    const auto syntax = node(id);
    const auto callee = node(syntax.callee());
    const auto& protocol = sem_.protocols[effect.value];
    auto arguments = c_.ast.children(id);
    auto check_arguments = [&] {
        for (auto argument : arguments) {
            expression(node(argument).operand());
        }
    };
    uint32_t index = 0;
    sem::FunctionId operation;
    for (uint32_t i = 0; i < protocol.requirements.size(); ++i) {
        if (sem_.functions[protocol.requirements[i].value].name == callee.name) {
            operation = protocol.requirements[i];
            index = i;
        }
    }
    if (!operation) {
        error(syntax.callee(), "E0201",
              "effect '" + effect_spelling(effect, id) + "' has no operation '" +
                  name(callee.name) + "'");
        check_arguments();
        return sem::TypeId{};
    }
    if (awaited_ != id) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0716",
             "'" + name(callee.name) + "' suspends until its handler answers",
             syntax.span,
             {},
             {"await it: a suspending operation is always marked"},
             {{{syntax.span.file, syntax.span.begin, syntax.span.begin}, "await ", true, 0}}});
    }
    const auto* scope = evidence_for(effect, callee.base());
    if (!scope) {
        check_arguments();
        return sem::TypeId{};
    }
    auto& route = sem_.request_routes[id.value];
    route.effect = effect;
    route.perform = true;
    route.operation = index;
    if (scope->handler) {
        route.handler = scope->source;
        auto frames = answer_frames(scope->handler, effect, id);
        if (!frames) {
            check_arguments();
            return sem::TypeId{};
        }
        sem_.request_routes[id.value].answer_frames = {frames->at(index)};
        return std::nullopt;
    }
    route.forward = true;
    const auto& signature = sem_.functions[operation.value];
    const auto& current = sem_.functions[function_.value];
    auto payload =
        sem_.types.record(sem_.types.enumeration(current.request).variants[index].payload);
    auto answered =
        sem_.types.record(sem_.types.enumeration(current.answer).variants[index].payload).fields;
    auto result = answered.empty() ? sem::builtin(mir::Builtin::Void) : answered.front().type;
    if (arguments.size() + 1 != signature.parameters.size()) {
        error(id, "E0207", "call arguments must match the declared parameter count");
        check_arguments();
        return info(id).type = result;
    }
    for (size_t i = 0; i < arguments.size(); ++i) {
        const auto argument = node(arguments[i]);
        const auto& parameter = signature.parameters[i + 1];
        auto expected = payload.fields[i].type;
        auto label = argument.name ? name(argument.name) : std::string("_");
        if (label != parameter.label) {
            error(arguments[i], "E0207",
                  parameter.label == "_" ? "this argument is unlabeled"
                                         : "expected argument label '" + parameter.label + ":'");
        }
        auto type = expression(argument.operand(), expected);
        mismatch(argument.operand(), expected, type);
        require_owned(argument.operand());
    }
    return info(id).type = result;
}

bool Collector::route_request(NodeId future, sem::FunctionId callee) {
    auto effect = sem_.functions[callee.value].requests;
    // An async callee may also wait on futures, which only an async function can wait out.
    if (sem_.functions[callee.value].async && !sem_.functions[function_.value].async) {
        error(future, "E0717",
              "'" + name(sem_.functions[callee.value].name) +
                  "' is async and uses a suspending effect; only an async function awaits it");
        return false;
    }
    const auto* scope = evidence_for(effect, future);
    if (!scope) {
        return false;
    }
    const auto& protocol = sem_.protocols[effect.value];
    std::vector<sem::TypeId> wanted;
    for (auto binding : sem_.functions[callee.value].request_bindings) {
        wanted.push_back(sem_.types.substitute(binding, sem_.types.environment(info(future).type)));
    }
    std::vector<sem::TypeId> offered;
    if (!scope->handler) {
        offered = sem_.functions[function_.value].request_bindings;
    } else {
        for (auto atom : protocol.primary) {
            offered.push_back(project_type(scope->handler, atom, future));
        }
    }
    auto failed = [](const std::vector<sem::TypeId>& types) {
        return std::any_of(types.begin(), types.end(), [](sem::TypeId type) { return !type; });
    };
    if (wanted != offered && silence(failed(wanted) || failed(offered))) {
        return false;
    }
    if (wanted != offered) {
        auto spelled = [&](const std::vector<sem::TypeId>& types) {
            std::string result = protocol.name + "<";
            for (size_t i = 0; i < types.size(); ++i) {
                result += (i ? ", " : "") + (types[i] ? sem_.types[types[i]].name : "?");
            }
            return result + ">";
        };
        error(future, "E0717",
              "'" + name(sem_.functions[callee.value].name) + "' uses " + spelled(wanted) +
                  ", but " +
                  (scope->handler ? "the handler in scope answers " : "this function uses ") +
                  spelled(offered));
        return false;
    }
    auto& route = sem_.request_routes[future.value];
    route.effect = effect;
    if (!scope->handler) {
        route.forward = true;
        return true;
    }
    if (sem_.protocols[effect.value].exclusive && !scope->writable) {
        error(future, "E0706",
              "'" + sem_.protocols[effect.value].name +
                  "' has mutating operations; the handler in scope is read-only here");
        return false;
    }
    route.handler = scope->source;
    auto handler = scope->handler;
    auto frames = answer_frames(handler, effect, future);
    if (!frames) {
        return false;
    }
    sem_.request_routes[future.value].answer_frames = std::move(*frames);
    for (auto requirement : sem_.protocols[effect.value].requirements) {
        Node call{NodeKind::Call, node(future).span};
        auto key = c_.ast.add(call);
        sem_.info.resize(c_.ast.size());
        info(key).resolution = sem::Resolution::Function;
        info(key).target = requirement.value;
        info(key).arguments = {{handler, {}}};
        sem_.functions[function_.value].calls.push_back(key);
        sem_.request_routes[future.value].operations.push_back(key);
    }
    return true;
}

std::optional<sem::TypeId> Collector::request_await(NodeId id, sem::TypeId type) {
    auto future = node(id).operand();
    auto suspends = [&](const sem::Module::RequestRoute& route) {
        if (route.forward && !defer_loop_depths_.empty()) {
            error(id, "E0284", "a deferred block cannot suspend with await");
        }
    };
    if (auto found = sem_.request_routes.find(future.value);
        found != sem_.request_routes.end() && found->second.perform) {
        suspends(found->second);
        info(id).resolution = sem::Resolution::Await;
        return info(id).type = type;
    }
    auto awaited = frame_function(type);
    if (!awaited || !sem_.functions[awaited.value].requesting) {
        return std::nullopt;
    }
    if (sem_.functions[awaited.value].generator) {
        return std::nullopt;
    }
    if (info(future).place && !sem_.types.copyable(type)) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0264",
             "awaiting '" + type_name(type) + "' transfers it; name the transfer explicitly",
             node(future).span,
             {},
             {"an awaited frame is consumed: it cannot be resumed again or dropped by its "
              "binding"},
             {{{node(future).span.file, node(future).span.begin, node(future).span.begin},
               "consume ",
               true}}});
        return sem::TypeId{};
    }
    require_owned(future);
    if (sem_.functions[awaited.value].yielding && !yielding_await(future, type, false)) {
        return sem::TypeId{};
    }
    if (!route_request(future, awaited)) {
        return sem::TypeId{};
    }
    suspends(sem_.request_routes.at(future.value));
    info(id).resolution = sem::Resolution::Await;
    return info(id).type = sem_.types.substitute(sem_.functions[awaited.value].output,
                                                 sem_.types.environment(type));
}
bool Collector::async_answers(sem::TypeId handler, sem::ProtocolId effect) {
    if (!handler || !sem_.protocols[effect.value].suspending ||
        sem_.types[handler].kind != sem::TypeKind::Record) {
        return false;
    }
    auto definition = sem_.types[handler].definition ? sem_.types[handler].definition : handler;
    auto found = sem_.conformances.find(definition.value);
    if (found == sem_.conformances.end()) {
        return false;
    }
    for (auto requirement : sem_.protocols[effect.value].requirements) {
        auto witness = found->second.find(requirement.value);
        if (witness != found->second.end() && witness->second &&
            sem_.functions[witness->second.value].async) {
            return true;
        }
    }
    return false;
}
std::optional<std::vector<sem::TypeId>>
Collector::answer_frames(sem::TypeId handler, sem::ProtocolId effect, NodeId where) {
    std::vector<sem::TypeId> frames;
    bool awaits = false;
    auto definition = sem_.types[handler].definition ? sem_.types[handler].definition : handler;
    auto found = sem_.conformances.find(definition.value);
    for (auto requirement : sem_.protocols[effect.value].requirements) {
        sem::TypeId frame;
        if (found != sem_.conformances.end() && sem_.types[handler].kind == sem::TypeKind::Record) {
            auto witness = found->second.find(requirement.value);
            if (witness != found->second.end() && witness->second &&
                sem_.functions[witness->second.value].async) {
                frame = sem_.types.substitute(sem_.functions[witness->second.value].result,
                                              sem_.types.environment(handler));
                awaits = true;
            }
        }
        frames.push_back(frame);
    }
    if (awaits && !sem_.functions[function_.value].async) {
        error(where, "E0717",
              "the handler in scope answers by awaiting; it is provided only inside an async "
              "function");
        return std::nullopt;
    }
    if (awaits && !defer_loop_depths_.empty()) {
        error(where, "E0284", "a deferred block cannot suspend with await");
        return std::nullopt;
    }
    return frames;
}
}
