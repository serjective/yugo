#include "../async_policy.h"
#include "analysis.h"
#include "collect.h"
#include "yugo/cfg/coroutine.h"
#include <algorithm>

namespace yugo::detail {
void Collector::declare_async(sem::Function& function, NodeId id, sem::FunctionId self) {
    auto syntax = node(id);
    auto reject = [&](std::string message) { error(id, "E0263", std::move(message)); };
    if (function.requirement) {
        reject("protocol requirements cannot be async; return a future type instead");
        return;
    }
    if (function.external || function.exported) {
        reject("an async function cannot have C linkage");
        return;
    }
    if (function.const_function) {
        reject("a const function cannot be async");
        return;
    }
    if (syntax.borrow_sources().count || (syntax.marks & EmptyDependencies) ||
        sem_.types.scoped(function.result)) {
        reject("an async result must be an owned value; views cannot outlive a suspension");
        return;
    }
    for (const auto& parameter : function.parameters) {
        if (parameter.convention != mir::Convention::Owned &&
            cfg::addressable_views(sem_.types, parameter.type)) {
            reject("an async function cannot borrow an aggregate of views; pass it by value");
            return;
        }
    }
    if (name(syntax.name) == "main" && !function.owner) {
        c_.diagnostics.emit({Severity::Error,
                             "E0263",
                             "main cannot be async",
                             syntax.span,
                             {},
                             {"run the future from a synchronous main with task.block_on"},
                             {}});
        return;
    }
    function.async = true;
    function.output = function.result;
    declare_frame(function, id, self);
}
void Collector::declare_frame(sem::Function& function, NodeId id, sem::FunctionId self) {
    auto syntax = node(id);
    // A frame outlives the call that created it, so it cannot hold the caller's
    // uninitialized storage.
    for (const auto& parameter : function.parameters) {
        if (parameter.convention == mir::Convention::Out) {
            error(id, "E0847", "async functions and generators cannot take out parameters");
            break;
        }
    }
    auto definition = sem_.types.record(function.qualified_name + ".frame");
    sem_.types[definition].declaration = id;
    sem_.types[definition].origin = syntax.span;
    sem_.types[definition].parameters = function.generics;
    sem::RecordType frame;
    frame.noncopyable = true;
    frame.coroutine = self;
    std::vector<cfg::BorrowSource> sources;
    for (uint32_t i = 0; i < function.parameters.size(); ++i) {
        const auto& parameter = function.parameters[i];
        auto held = parameter.convention == mir::Convention::Owned
                        ? parameter.type
                        : sem_.types.pointer(parameter.type,
                                             parameter.convention == mir::Convention::Inout, true);
        frame.fields.push_back({"$" + std::to_string(i), held, false, syntax.span});
        if (parameter.convention != mir::Convention::Owned || sem_.types.scoped(parameter.type)) {
            sources.push_back(i);
        }
    }
    // Frames borrow handlers until completion or drop; owned evidence instead retains a
    // shared handle so the frame can remain owned.
    for (const auto& entry : function.evidence) {
        auto i = static_cast<uint32_t>(frame.fields.size());
        if (entry.owned) {
            frame.fields.push_back(
                {"$" + std::to_string(i), entry.type, false, node(entry.syntax).span});
            continue;
        }
        frame.fields.push_back(
            {"$" + std::to_string(i),
             sem_.types.pointer(entry.type, entry.convention == mir::Convention::Inout, true),
             false, node(entry.syntax).span});
        sources.push_back(i);
    }
    sem_.types.record(definition) = std::move(frame);
    ++sem_.types.unsummarized_frames;
    function.frame = definition;
    function.result = self_application(definition);
    // Frame field i holds parameter i, so each field depends on its own input only,
    // keeping each borrowed parameter's exclusivity.
    cfg::BorrowContract contract;
    contract.sources = sources;
    for (auto source : sources) {
        contract.components.push_back({{source.input}, {source}});
    }
    auto canonical = cfg::canonical_contract(sem_.types, function.result, contract, true);
    function.borrow_contract = canonical ? *canonical : cfg::BorrowContract{std::move(sources)};
}
void Collector::declare_generator(sem::Function& function, NodeId id, sem::FunctionId self) {
    auto syntax = node(id);
    auto reject = [&](std::string message, std::string note = {}) {
        std::vector<std::string> notes;
        if (!note.empty()) {
            notes.push_back(std::move(note));
        }
        c_.diagnostics.emit(
            {Severity::Error, "E0230", std::move(message), syntax.span, {}, std::move(notes), {}});
    };
    if (syntax.modifiers & Async) {
        if (!function.async || !async_iterator_contract(id)) {
            return;
        }
        if (function.output == sem::builtin(mir::Builtin::Void)) {
            reject("a generator must yield a storable type");
            return;
        }
        function.generator = true;
        function.element = function.output;
        function.output = sem::builtin(mir::Builtin::Void);
        return;
    }
    if (function.requirement) {
        reject("protocol requirements cannot be generators",
               "require a method that returns a core.Iterator instead");
        return;
    }
    if (function.external || function.exported) {
        reject("a generator cannot have C linkage");
        return;
    }
    if (function.const_function) {
        reject("a const function cannot be a generator");
        return;
    }
    if (function.result == sem::builtin(mir::Builtin::Void)) {
        reject("a generator must yield a storable type");
        return;
    }
    if (syntax.borrow_sources().count || (syntax.marks & EmptyDependencies) ||
        sem_.types.scoped(function.result)) {
        reject("a generator yields owned values; views cannot outlive a suspension",
               "yield an index or an owned copy");
        return;
    }
    for (const auto& parameter : function.parameters) {
        if (parameter.convention != mir::Convention::Owned &&
            cfg::addressable_views(sem_.types, parameter.type)) {
            reject("a generator cannot borrow an aggregate of views", "pass it by value");
            return;
        }
    }
    if (name(syntax.name) == "main" && !function.owner) {
        reject("main cannot be a generator");
        return;
    }
    function.generator = true;
    function.element = function.result;
    function.output = sem::builtin(mir::Builtin::Void);
    declare_frame(function, id, self);
}
void Collector::declare_yielding(sem::Function& function, NodeId id, sem::FunctionId self,
                                 NodeId entry) {
    auto syntax = node(id);
    auto reject = [&](std::string message, std::string note = {}) {
        std::vector<std::string> notes;
        if (!note.empty()) {
            notes.push_back(std::move(note));
        }
        c_.diagnostics.emit({Severity::Error,
                             "E0230",
                             std::move(message),
                             node(entry).span,
                             {},
                             std::move(notes),
                             {}});
    };
    if (syntax.modifiers & Async) {
        reject("an async function cannot use Yield<T>",
               "yield from a generator's helpers, or await futures from an async function");
        return;
    }
    if (syntax.marks & Generator) {
        reject("a generator already yields; its helpers use Yield<T>",
               "remove 'uses Yield<...>' and keep '-> yields T'");
        return;
    }
    if (function.requirement) {
        reject("protocol requirements cannot use Yield<T>");
        return;
    }
    if (function.external || function.exported) {
        reject("a function that uses Yield<T> cannot have C linkage");
        return;
    }
    if (function.const_function) {
        reject("a const function cannot use Yield<T>");
        return;
    }
    if (name(syntax.name) == "main" && !function.owner) {
        reject("main cannot use Yield<T>");
        return;
    }
    if (!step_contract(entry)) {
        return;
    }
    auto element = resolve_type(c_.ast.children(entry).front());
    if (!element) {
        return;
    }
    if (element == sem::builtin(mir::Builtin::Void) || sem_.types.scoped(element)) {
        reject("Yield<T> yields owned, storable values; views cannot outlive a suspension",
               "yield an index or an owned copy");
        return;
    }
    if (syntax.borrow_sources().count || (syntax.marks & EmptyDependencies) ||
        sem_.types.scoped(function.result)) {
        reject("a function that uses Yield<T> returns an owned value; views cannot outlive a "
               "suspension");
        return;
    }
    for (const auto& parameter : function.parameters) {
        if (parameter.convention != mir::Convention::Owned &&
            cfg::addressable_views(sem_.types, parameter.type)) {
            reject("a function that uses Yield<T> cannot borrow an aggregate of views",
                   "pass it by value");
            return;
        }
    }
    function.yielding = true;
    function.element = element;
    function.output = function.result;
    declare_frame(function, id, self);
}
bool Collector::step_contract(NodeId where) {
    if (sem_.step_type) {
        return true;
    }
    auto step = sem_.types.named("core.Step");
    sem_.async_step_type = sem_.types.named("core.AsyncStep");
    sem_.generator_step_type = sem_.types.named("core.GeneratorStep");
    sem_.async_generator_step_type = sem_.types.named("core.AsyncGeneratorStep");
    sem_.yielding_step_type = sem_.types.named("core.YieldingStep");
    if (!step || !sem_.async_step_type || !sem_.generator_step_type ||
        !sem_.async_generator_step_type || !sem_.yielding_step_type) {
        c_.diagnostics.emit({Severity::Error,
                             "E0230",
                             "Yield<T> and suspending effects require the core module",
                             node(where).span,
                             {},
                             {"import core, which declares their step values"},
                             {}});
        return false;
    }
    sem_.step_type = step;
    return true;
}
void Collector::iterator_requirements() {
    auto iterator = protocol_names_.find("core.Iterator");
    if (iterator == protocol_names_.end()) {
        return;
    }
    for (auto requirement : sem_.protocols[iterator->second.value].requirements) {
        auto spelling = name(sem_.functions[requirement.value].name);
        if (spelling == "next") {
            sem_.next_requirement = requirement;
        } else if (spelling == "step") {
            sem_.iterator_step_requirement = requirement;
        }
    }
    if (sem_.next_requirement) {
        sem_.iterator_protocol = iterator->second;
    }
}
bool Collector::iterator_contract(NodeId where) {
    if (sem_.iterator_protocol) {
        return true;
    }
    if (protocol_names_.find("core.Iterator") == protocol_names_.end()) {
        c_.diagnostics.emit({Severity::Error,
                             "E0230",
                             "generators require the core module",
                             node(where).span,
                             {},
                             {"import core, which declares Iterator"},
                             {}});
        return false;
    }
    error(where, "E0901", "core.Iterator does not declare next");
    return false;
}
void Collector::conform_generator(sem::FunctionId id) {
    auto& function = sem_.functions[id.value];
    if (function.async) {
        conform_async_generator(id);
        return;
    }
    if (!function.generator || function.requesting || !iterator_contract(function.syntax)) {
        return;
    }
    auto definition = function.frame;
    sem_.types[definition].protocols.push_back(sem_.iterator_protocol);
    for (auto associated : sem_.types.protocol_associated[sem_.iterator_protocol.value]) {
        auto member = sem_.types.associated_types[associated.value].name;
        if (name(member) == "Element") {
            sem_.types[definition].associated[member.value] = {function.syntax, function.element};
        }
    }
    sem::Function adapter;
    adapter.syntax = function.syntax;
    adapter.name = c_.atoms.intern("next");
    adapter.qualified_name = function.qualified_name + ".frame.next";
    adapter.symbol = function.symbol + "_next";
    adapter.span = function.span;
    adapter.generics = function.generics;
    adapter.constraints = function.constraints;
    adapter.cpu_features = function.cpu_features;
    adapter.owner = function.result;
    adapter.body_checked = true;
    adapter.polls = id;
    adapter.parameters.push_back({"self", "_", function.result, mir::Convention::Inout});
    adapter.result = sem_.types.optional(function.element);
    auto target = sem::FunctionId{static_cast<uint32_t>(sem_.functions.size())};
    sem_.functions.push_back(std::move(adapter));
    sem_.conformances[definition.value][sem_.next_requirement.value] = target;
    if (auto step = sem_.iterator_step_requirement) {
        sem_.conformances[definition.value][step.value] =
            sem_.functions[step.value].default_implementation;
    }
}
bool Collector::async_iterator_contract(NodeId where) {
    if (sem_.async_iterator_protocol) {
        return true;
    }
    auto protocol = protocol_names_.find("core.AsyncIterator");
    auto next = sem_.types.named("core.AsyncNext");
    if (protocol == protocol_names_.end() || !next || !future_contract(where)) {
        c_.diagnostics.emit({Severity::Error,
                             "E0230",
                             "async generators and 'for await' require the core module",
                             node(where).span,
                             {},
                             {"import core, which declares AsyncIterator and AsyncNext"},
                             {}});
        return false;
    }
    for (auto requirement : sem_.protocols[protocol->second.value].requirements) {
        if (name(sem_.functions[requirement.value].name) == "poll_next") {
            sem_.poll_next_requirement = requirement;
        }
    }
    if (!sem_.poll_next_requirement) {
        error(where, "E0901", "core.AsyncIterator does not declare poll_next");
        return false;
    }
    sem_.async_iterator_protocol = protocol->second;
    sem_.async_next_type = next;
    return true;
}
void Collector::conform_async_generator(sem::FunctionId id) {
    auto& function = sem_.functions[id.value];
    if (!function.generator || function.requesting || !async_iterator_contract(function.syntax)) {
        return;
    }
    auto definition = function.frame;
    auto protocol = sem_.async_iterator_protocol;
    sem_.types[definition].protocols.push_back(protocol);
    for (auto associated : sem_.types.protocol_associated[protocol.value]) {
        auto member = sem_.types.associated_types[associated.value].name;
        if (name(member) == "Element") {
            sem_.types[definition].associated[member.value] = {function.syntax, function.element};
        }
    }
    sem::Function adapter;
    adapter.syntax = function.syntax;
    adapter.name = c_.atoms.intern("poll_next");
    adapter.qualified_name = function.qualified_name + ".frame.poll_next";
    adapter.symbol = function.symbol + "_poll_next";
    adapter.span = function.span;
    adapter.generics = function.generics;
    adapter.constraints = function.constraints;
    adapter.cpu_features = function.cpu_features;
    adapter.owner = function.result;
    adapter.unsafe = true;
    adapter.body_checked = true;
    adapter.polls = id;
    adapter.parameters.push_back({"self", "_", function.result, mir::Convention::Inout});
    adapter.parameters.push_back({"context", "_", sem_.context_type, mir::Convention::Borrowing});
    adapter.result = sem_.types.apply(sem_.async_next_type, {{function.element, {}}});
    auto target = sem::FunctionId{static_cast<uint32_t>(sem_.functions.size())};
    sem_.functions.push_back(std::move(adapter));
    sem_.conformances[definition.value][sem_.poll_next_requirement.value] = target;
}
bool Collector::future_contract(NodeId where) {
    if (sem_.future_protocol) {
        return true;
    }
    auto future = protocol_names_.find("core.Future");
    auto poll = sem_.types.named("core.Poll");
    auto context = sem_.types.named("core.Context");
    if (future == protocol_names_.end() || !poll || !context) {
        c_.diagnostics.emit({Severity::Error,
                             "E0263",
                             "async functions and futures require the core module",
                             node(where).span,
                             {},
                             {"import core, which declares Future, Poll and Context"},
                             {}});
        return false;
    }
    const auto& protocol = sem_.protocols[future->second.value];
    for (auto requirement : protocol.requirements) {
        if (name(sem_.functions[requirement.value].name) == "poll") {
            sem_.poll_requirement = requirement;
        }
    }
    if (!sem_.poll_requirement) {
        error(where, "E0901", "core.Future does not declare poll");
        return false;
    }
    sem_.future_protocol = future->second;
    sem_.poll_type = poll;
    sem_.context_type = context;
    return true;
}
void Collector::conform_frame(sem::FunctionId id) {
    auto& function = sem_.functions[id.value];
    // An async function that uses a suspending effect is driven only by an await that can
    // answer its requests; it is not a Future, and neither is an async generator.
    if (!function.async || function.requesting || function.generator ||
        !future_contract(function.syntax)) {
        return;
    }
    auto definition = function.frame;
    sem_.types[definition].protocols.push_back(sem_.future_protocol);
    // A Void body completes with the empty tuple: Poll payloads must be storable.
    auto output =
        function.output == builtin(mir::Builtin::Void) ? sem_.types.tuple({}) : function.output;
    for (auto associated : sem_.types.protocol_associated[sem_.future_protocol.value]) {
        auto member = sem_.types.associated_types[associated.value].name;
        if (name(member) == "Output") {
            sem_.types[definition].associated[member.value] = {function.syntax, output};
        }
    }
    sem::Function adapter;
    adapter.syntax = function.syntax;
    adapter.name = c_.atoms.intern("poll");
    adapter.qualified_name = function.qualified_name + ".frame.poll";
    adapter.symbol = function.symbol + "_poll";
    adapter.span = function.span;
    adapter.generics = function.generics;
    adapter.constraints = function.constraints;
    adapter.cpu_features = function.cpu_features;
    adapter.owner = function.result;
    adapter.unsafe = true;
    adapter.body_checked = true;
    adapter.polls = id;
    adapter.parameters.push_back({"self", "_", function.result, mir::Convention::Inout});
    adapter.parameters.push_back({"context", "_", sem_.context_type, mir::Convention::Borrowing});
    adapter.result = sem_.types.apply(sem_.poll_type, {{output, {}}});
    auto target = sem::FunctionId{static_cast<uint32_t>(sem_.functions.size())};
    sem_.functions.push_back(std::move(adapter));
    sem_.conformances[definition.value][sem_.poll_requirement.value] = target;
}
sem::FunctionId Collector::frame_function(sem::TypeId type) {
    if (!type || sem_.types[type].kind != sem::TypeKind::Record) {
        return {};
    }
    auto definition = sem_.types[type].definition ? sem_.types[type].definition : type;
    return sem_.types.record(definition).coroutine;
}
sem::TypeId Collector::future_output(sem::TypeId type, NodeId where) {
    if (!type) {
        return {};
    }
    if (auto function = frame_function(type)) {
        if (sem_.functions[function.value].generator) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0230",
                 "a generator cannot be awaited",
                 node(where).span,
                 {},
                 {sem_.functions[function.value].async ? "iterate it with 'for await x in'"
                  : sem_.functions[function.value].requesting
                      ? "iterate it with a 'for' loop, which answers its requests"
                      : "iterate it with 'for x in consume' or call next()"},
                 {}});
            return {};
        }
        return sem_.types.substitute(sem_.functions[function.value].output,
                                     sem_.types.environment(type));
    }
    if (!future_contract(where)) {
        return {};
    }
    if (!sem_.types.conforms(type, sem_.future_protocol)) {
        c_.diagnostics.emit({Severity::Error,
                             "E0266",
                             "'" + type_name(type) + "' is not a future",
                             node(where).span,
                             {},
                             {"await an async call, or a value whose type conforms to core.Future"},
                             {}});
        return {};
    }
    return project_type(type, c_.atoms.intern("Output"), where);
}
bool Collector::yielding_await(NodeId future, sem::TypeId type, bool joined) {
    const auto& current = sem_.functions[function_.value];
    auto awaited = frame_function(type);
    // A frame that passes requests up is awaited alone, so each request reaches one driver.
    if (joined && awaited && sem_.functions[awaited.value].requesting) {
        c_.diagnostics.emit({Severity::Error,
                             "E0717",
                             "a function that uses a suspending effect is awaited alone, not "
                             "joined or selected",
                             node(future).span,
                             {},
                             {"await each such call in its own statement"},
                             {}});
        return false;
    }
    bool helper = awaited && sem_.functions[awaited.value].yielding;
    if (!helper && (!current.yields() || current.async)) {
        return true;
    }
    auto report = [&](std::string message, std::vector<Label> labels, std::string note) {
        c_.diagnostics.emit({Severity::Error,
                             "E0230",
                             std::move(message),
                             node(future).span,
                             std::move(labels),
                             {std::move(note)},
                             {}});
        return false;
    };
    if (!helper) {
        return report(
            current.generator ? "a generator awaits only functions that use Yield<T>"
                              : "a function that uses Yield<T> awaits only functions "
                                "that use Yield<T>",
            {{node(current.syntax).span,
              current.generator ? "this function is a generator" : "this function uses Yield<T>"}},
            "await futures in an async function and pass the results in");
    }
    const auto& callee = sem_.functions[awaited.value];
    if (!current.yields()) {
        return report("'" + name(callee.name) +
                          "' uses Yield<T>: a generator, or another function that yields the "
                          "same element, awaits it",
                      {{callee.span, "declared here"}},
                      "call it from a generator, which yields what it yields");
    }
    if (joined) {
        return report("a function that uses Yield<T> is awaited alone, not joined or selected", {},
                      "await each helper in its own statement");
    }
    auto element = sem_.types.substitute(callee.element, sem_.types.environment(type));
    if (element != current.element) {
        return report("'" + name(callee.name) + "' yields '" + type_name(element) +
                          "', but this function yields '" + type_name(current.element) + "'",
                      {{callee.span, "declared here"}},
                      "a helper's elements pass through unchanged; yield the same type");
    }
    return true;
}
bool Collector::await_allowed(NodeId id) {
    const auto& function = sem_.functions[function_.value];
    if (function.closure && !function.async) {
        c_.diagnostics.emit({Severity::Error,
                             "E0263",
                             "'await' requires an async closure",
                             node(id).span,
                             {{node(function.syntax).span, "this closure is not async"}},
                             {"mark it after its captures: '{ [] async () -> T in ... }'"},
                             {}});
        return false;
    }
    if (function.const_function || function.global_initializer() || constant_context_) {
        error(id, "E0263", "await requires a runtime async function");
        return false;
    }
    if (!function.async && !function.yields()) {
        c_.diagnostics.emit({Severity::Error,
                             "E0263",
                             "'await' requires an enclosing async function",
                             node(id).span,
                             {{node(function.syntax).span, "this function is not async"}},
                             {"mark the function 'async func', or run the future with "
                              "task.block_on from synchronous code"},
                             {}});
        return false;
    }
    if (!defer_loop_depths_.empty()) {
        error(id, "E0284", "a deferred block cannot suspend with await");
        return false;
    }
    return true;
}
void Collector::poll_call(NodeId future, sem::TypeId type) {
    if (frame_function(type)) {
        return;
    }
    Node call{NodeKind::Call, node(future).span};
    auto key = c_.ast.add(call);
    sem_.info.resize(c_.ast.size());
    info(key).resolution = sem::Resolution::Function;
    info(key).target = sem_.poll_requirement.value;
    info(key).arguments = {{type, {}}};
    sem_.poll_calls[future.value] = key;
    sem_.functions[function_.value].calls.push_back(key);
}
sem::TypeId Collector::loop_step(NodeId id, sem::TypeId type) {
    auto source = node(id).operand();
    if (auto generator = frame_function(type)) {
        const auto& function = sem_.functions[generator.value];
        if (function.requesting) {
            if (!route_request(source, generator)) {
                return {};
            }
            if (sem_.request_routes.at(source.value).forward && !defer_loop_depths_.empty()) {
                error(id, "E0284", "a deferred block cannot suspend with await");
                return {};
            }
        }
        info(id).resolution = sem::Resolution::Await;
        return info(id).type = sem_.types.optional(
                   sem_.types.substitute(function.element, sem_.types.environment(type)));
    }
    auto element = project_type(type, c_.atoms.intern("Element"), source);
    if (!element) {
        return {};
    }
    Node call{NodeKind::Call, node(source).span};
    auto key = c_.ast.add(call);
    sem_.info.resize(c_.ast.size());
    info(key).resolution = sem::Resolution::Function;
    info(key).target = sem_.poll_next_requirement.value;
    info(key).arguments = {{type, {}}};
    info(key).type = sem_.types.apply(sem_.async_next_type, {{element, {}}});
    sem_.poll_calls[source.value] = key;
    sem_.functions[function_.value].calls.push_back(key);
    info(id).resolution = sem::Resolution::Await;
    return info(id).type = sem_.types.optional(element);
}
sem::TypeId Collector::await_expression(NodeId id) {
    auto syntax = node(id);
    if (syntax.op == TokenKind::For) {
        auto type = expression(syntax.operand());
        return type ? loop_step(id, type) : sem::TypeId{};
    }
    auto operand = node(syntax.operand());
    sem::TypeId first;
    if (operand.kind != NodeKind::Tuple) {
        auto saved = std::exchange(awaited_, syntax.operand());
        first = expression(syntax.operand());
        awaited_ = saved;
        if (!first) {
            return {};
        }
        if (auto routed = request_await(id, first)) {
            return *routed;
        }
    }
    if constexpr (!user_async_enabled) {
        const auto frame = frame_function(first);
        if (!(frame && sem_.functions[frame.value].yielding) && !user_async_allowed(id)) {
            return {};
        }
    }
    bool allowed = await_allowed(id);
    std::vector<NodeId> futures;
    if (operand.kind == NodeKind::Tuple) {
        auto elements = c_.ast.children(syntax.operand());
        futures.assign(elements.begin(), elements.end());
        if (futures.size() > 16) {
            error(id, "E0252", "a joined await accepts at most 16 futures");
            return {};
        }
    } else {
        futures.push_back(syntax.operand());
    }
    std::vector<sem::TypeId> outputs;
    sem::TypeId single;
    for (auto future : futures) {
        auto type = first ? first : expression(future);
        if (!type) {
            return {};
        }
        if (allowed && !yielding_await(future, type, futures.size() > 1)) {
            return {};
        }
        if (info(future).place && !sem_.types.copyable(type)) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0264",
                 "awaiting '" + type_name(type) + "' transfers it; name the transfer explicitly",
                 node(future).span,
                 {},
                 {"an awaited future is consumed: it cannot be polled again or dropped by its "
                  "binding"},
                 {{{node(future).span.file, node(future).span.begin, node(future).span.begin},
                   "consume ",
                   true}}});
            return {};
        }
        require_owned(future);
        auto output = future_output(type, future);
        if (!output) {
            return {};
        }
        if (allowed) {
            poll_call(future, type);
        }
        // A single await of a Void body is Void; joined Void results occupy `()` slots.
        single = output;
        outputs.push_back(output == builtin(mir::Builtin::Void) ? sem_.types.tuple({}) : output);
    }
    if (!allowed) {
        return {};
    }
    info(id).resolution = sem::Resolution::Await;
    if (operand.kind == NodeKind::Tuple) {
        info(syntax.operand()).type = sem_.types.tuple(outputs);
        return info(id).type = sem_.types.tuple(outputs);
    }
    return info(id).type = single;
}
bool Collector::check_select(NodeId id) {
    auto arms = c_.ast.children(id);
    if (!await_allowed(id)) {
        return false;
    }
    if (arms.empty() || arms.size() > 64) {
        error(id, "E0252", "a select statement needs between one and 64 arms");
        return false;
    }
    std::vector<NodeId> ordered(arms.begin(), arms.end());
    bool all_return = true;
    for (auto arm_id : ordered) {
        auto arm = node(arm_id);
        auto type = expression(arm.operand());
        if (type && !yielding_await(arm.operand(), type, true)) {
            return false;
        }
        if (!type) {
            all_return = false;
            continue;
        }
        if (info(arm.operand()).place && !sem_.types.copyable(type)) {
            error(arm.operand(), "E0264",
                  "a select arm consumes its future; write 'consume' to transfer the binding");
        }
        require_owned(arm.operand());
        auto output = future_output(type, arm.operand());
        if (!output) {
            all_return = false;
            continue;
        }
        poll_call(arm.operand(), type);
        info(arm_id).type = output == builtin(mir::Builtin::Void) ? sem_.types.tuple({}) : output;
        output = info(arm_id).type;
        scopes_.emplace_back();
        if (arm.name) {
            info(arm_id).target = add_local(arm_id, arm.name, output, false);
        } else {
            info(arm_id).target = 0;
        }
        ++select_depth_;
        all_return = block(arm.body()) && all_return;
        --select_depth_;
        scopes_.pop_back();
    }
    return all_return;
}
namespace {
// Frame definitions stored inline in a type: indirection (views, pointers, owners,
// erasure) bounds a type's size, so only inline storage can make a frame recursive.
void inline_frames(sem::Types& types, sem::TypeId type, std::vector<sem::TypeId>& frames,
                   unsigned depth = 0) {
    if (!types.valid(type) || depth > 256) {
        return;
    }
    switch (types[type].kind) {
    case sem::TypeKind::Record:
    case sem::TypeKind::Tuple: {
        auto definition = types[type].definition ? types[type].definition : type;
        if (types.record(definition).coroutine) {
            frames.push_back(type);
            return;
        }
        auto fields = types.record(type).fields;
        for (const auto& field : fields) {
            inline_frames(types, field.type, frames, depth + 1);
        }
        return;
    }
    case sem::TypeKind::Enum: {
        auto variants = types.enumeration(type).variants;
        for (const auto& variant : variants) {
            inline_frames(types, variant.payload, frames, depth + 1);
        }
        return;
    }
    case sem::TypeKind::Array:
        inline_frames(types, types.array(type).element, frames, depth + 1);
        return;
    case sem::TypeKind::Cell:
        inline_frames(types, types.cell(type).element, frames, depth + 1);
        return;
    case sem::TypeKind::ManualStorage:
        inline_frames(types, types.manual_storage(type).element, frames, depth + 1);
        return;
    default:
        return;
    }
}
}
void Collector::summarize_frames() {
    detail::AnalysisProgram program{sem_.types, sem_.bodies, sem_.body_definitions,
                                    sem_.body_scalar_inputs, sem_.globals};
    std::vector<sem::FunctionId> asyncs;
    const auto& analyzed = c_.analysis_scope;
    for (uint32_t i = 1; i < sem_.functions.size(); ++i) {
        const auto& function = sem_.functions[i];
        if (!function.coroutine() || !function.frame || i >= analyzed.size() || !analyzed[i]) {
            continue;
        }
        asyncs.push_back(sem::FunctionId{i});
        const auto& body = sem_.bodies[i];
        auto residents = cfg::coroutine_residents(program, body);
        if (!residents) {
            c_.diagnostics.error("E0900", function.span,
                                 "coroutine residency analysis exceeds its budget");
            continue;
        }
        auto& held = frame_residents_[function.frame.value];
        auto& frame = sem_.types.record(function.frame);
        frame.resident.clear();
        for (auto local : *residents) {
            const auto& data = body.locals[local.value];
            held.push_back({data.type, data.span});
            if (!data.parameter) {
                frame.resident.push_back(data.type);
            }
            // A generator's frame moves with the generator between resumes, and so does a
            // Yield<T> function's, held inline by one; an async frame is pinned from its first
            // poll, before any local exists.
            if (function.yields() && !data.parameter && !sem_.types.movable(data.type)) {
                immovable_error(data.span,
                                "'" + type_name(data.type) +
                                    "' is immovable, but it is held across a 'yield'",
                                data.type,
                                {"a generator's frame moves with the generator between resumes",
                                 "end its lifetime before the 'yield', or keep it behind an "
                                 "owner such as a PinnedBox"});
            }
        }
        frame.summarized = true;
    }
    sem_.types.unsummarized_frames = 0;
    if (!c_.ok()) {
        return;
    }
    // Inline frame containment must be acyclic; a cycle has unbounded size.
    std::unordered_map<uint32_t, std::vector<std::pair<sem::TypeId, SourceSpan>>> edges;
    for (auto id : asyncs) {
        auto definition = sem_.functions[id.value].frame;
        for (auto [type, span] : frame_residents_[definition.value]) {
            std::vector<sem::TypeId> frames;
            inline_frames(sem_.types, type, frames);
            for (auto frame : frames) {
                auto child = sem_.types[frame].definition ? sem_.types[frame].definition : frame;
                edges[definition.value].push_back({child, span});
            }
        }
    }
    std::unordered_map<uint32_t, uint8_t> state; // 1 on the path, 2 finished
    std::vector<std::pair<sem::TypeId, SourceSpan>> path;
    std::function<bool(sem::TypeId)> visit = [&](sem::TypeId frame) {
        state[frame.value] = 1;
        for (auto [child, span] : edges[frame.value]) {
            path.push_back({frame, span});
            if (state[child.value] == 1) {
                auto function = sem_.types.record(child).coroutine;
                bool generator = sem_.functions[function.value].generator;
                bool requesting = sem_.functions[function.value].requesting;
                bool yielding = sem_.functions[function.value].yielding || requesting;
                Diagnostic diagnostic{
                    Severity::Error,
                    "E0265",
                    std::string(generator  ? "generator '"
                                : yielding ? "function '"
                                           : "async function '") +
                        sem_.functions[function.value].qualified_name +
                        "' stores its own frame inline; the " +
                        (generator  ? "generator"
                         : yielding ? "frame"
                                    : "future") +
                        " would have unbounded size",
                    sem_.functions[function.value].span,
                    {},
                    {generator ? "hold the recursive generator behind an owner, or iterate "
                                 "without recursion"
                     : requesting
                         ? "a function that uses a suspending effect cannot await itself; iterate "
                           "with an explicit stack instead of recursion"
                     : yielding
                         ? "a function that uses Yield<T> cannot await itself; iterate with an "
                           "explicit stack instead of recursion"
                         : "box the recursive future behind an owner, for example "
                           "core.BoxedFuture"},
                    {}};
                bool started = false;
                for (auto [owner, where] : path) {
                    started = started || owner == child;
                    if (started) {
                        auto name =
                            sem_.functions[sem_.types.record(owner).coroutine.value].qualified_name;
                        diagnostic.labels.push_back(
                            {where, "the frame of '" + name + "' holds this across a suspension"});
                    }
                }
                c_.diagnostics.emit(std::move(diagnostic));
                return false;
            }
            if (!state[child.value] && !visit(child)) {
                return false;
            }
            path.pop_back();
        }
        state[frame.value] = 2;
        return true;
    };
    for (auto id : asyncs) {
        auto definition = sem_.functions[id.value].frame;
        path.clear();
        if (!state[definition.value] && !visit(definition)) {
            return;
        }
    }
    for (const auto& obligation : pending_frame_obligations_) {
        for (bool send : {true, false}) {
            if (send ? !obligation.send : !obligation.sync) {
                continue;
            }
            auto holds = [&](sem::TypeId type) {
                return send ? sem_.types.sendable(type) : sem_.types.shareable(type);
            };
            if (holds(obligation.type)) {
                continue;
            }
            std::string contract = send ? "Send" : "Sync";
            Diagnostic diagnostic{Severity::Error,
                                  "E0250",
                                  "'" + type_name(obligation.type) + "' does not satisfy " +
                                      contract,
                                  node(obligation.where).span,
                                  {},
                                  {"a future is " + contract +
                                   " only when everything it holds across await is " + contract},
                                  {}};
            if (obligation.requirement) {
                diagnostic.labels.push_back(
                    {node(obligation.requirement).span, "generic requirement declared here"});
            }
            std::vector<sem::TypeId> frames;
            inline_frames(sem_.types, obligation.type, frames);
            if (frames.empty() && sem_.types[obligation.type].kind == sem::TypeKind::Owner) {
                inline_frames(sem_.types, sem_.types.owner(obligation.type).element, frames);
            }
            for (auto frame : frames) {
                auto definition =
                    sem_.types[frame].definition ? sem_.types[frame].definition : frame;
                auto environment = sem_.types.environment(frame);
                for (auto [held, span] : frame_residents_[definition.value]) {
                    auto type = sem_.types.substitute(held, environment);
                    if (!holds(type)) {
                        diagnostic.labels.push_back(
                            {span, "'" + type_name(type) + "' is held across a suspension"});
                        break;
                    }
                }
            }
            c_.diagnostics.emit(std::move(diagnostic));
        }
    }
    pending_frame_obligations_.clear();
}
}

namespace yugo {
void summarize_frames(Compilation& compilation) {
    compilation.collect_state->summarize_frames();
}
}
