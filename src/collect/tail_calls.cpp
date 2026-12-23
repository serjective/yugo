#include "collect.h"

// Tail-call cleanup precedes transfer. Matching signatures permit reuse of incoming
// storage; mandatory CFG checks reject frame-rooted addresses, while optional borrow
// validation checks dependencies carried inside owned views.
namespace yugo::detail {
namespace {
bool has_attribute(const Compilation& c, NodeId declaration, std::string_view spelling) {
    for (auto attribute : c.ast.children(c.ast[declaration].attributes)) {
        if (c.atoms.get(c.ast[attribute].name) == spelling) {
            return true;
        }
    }
    return false;
}
const char* convention_word(mir::Convention convention) {
    switch (convention) {
    case mir::Convention::Borrowing:
        return "borrowing ";
    case mir::Convention::Inout:
        return "inout ";
    case mir::Convention::Out:
        return "out ";
    default:
        return "";
    }
}
} // namespace

bool Collector::check_become(NodeId id) {
    const auto syntax = node(id);
    const auto call = syntax.operand();
    const auto caller_id = function_;
    // A copy: checking the operand may add functions (instances, closures).
    const auto caller = sem_.functions[caller_id.value];
    const auto expected = caller.result;
    // Replacing `become` with `return` keeps the program meaningful, but changes when the
    // caller's locals end and drops the stack guarantee, so it is only a suggestion.
    const SourceSpan keyword{syntax.span.file, syntax.span.begin, syntax.span.begin + 6};
    bool reported = false;
    auto reject = [&](std::string code, std::string message, std::vector<Label> labels = {},
                      std::vector<std::string> notes = {}) {
        if (reported) {
            return;
        }
        reported = true;
        c_.diagnostics.emit({Severity::Error,
                             std::move(code),
                             std::move(message),
                             syntax.span,
                             std::move(labels),
                             std::move(notes),
                             {{keyword, "return", false}}});
    };
    auto context = [&]() -> std::string {
        if (!defer_loop_depths_.empty()) {
            return "'become' cannot leave a deferred block";
        }
        if (provide_depth_) {
            return "'become' cannot leave a 'provide' block: its handlers end before the call";
        }
        if (caller.coroutine()) {
            return "an async function, a generator or a function that uses a suspending effect "
                   "cannot make a tail call: its frame outlives each return";
        }
        if (caller.closure || caller.inline_handler) {
            return "a closure body cannot make a tail call";
        }
        if (caller.gpu_entry) {
            return "a GPU entry point cannot make a tail call";
        }
        if (caller.syntax && has_attribute(c_, caller.syntax, "test")) {
            return "a @test function keeps its frame for failure traces, so it cannot make a "
                   "tail call";
        }
        for (const auto& parameter : caller.parameters) {
            if (parameter.convention == mir::Convention::Out) {
                return "a function with out parameters cannot make a tail call: its out "
                       "arguments are committed after the call";
            }
        }
        for (const auto& entry : caller.evidence) {
            if (entry.row || entry.owned) {
                return "a function with an effect variable or owned evidence cannot make a "
                       "tail call";
            }
        }
        return {};
    };
    if (auto problem = context(); !problem.empty()) {
        reject("E0296", problem);
    }
    if (!call || node(call).kind != NodeKind::Call) {
        reject("E0296", "'become' needs a call to a function, a method or a function value");
        if (call) {
            expression(call, expected);
        }
        return true;
    }
    auto saved_call = std::exchange(become_call_, call);
    become_signature_.reset();
    auto actual = expression(call, expected);
    become_call_ = saved_call;
    require_owned(call);
    if (reported || silence(!actual)) {
        return true;
    }
    mismatch(call, expected, actual);

    struct Entry {
        sem::TypeId type;
        mir::Convention convention;
    };
    std::vector<Entry> parameters;
    std::vector<std::pair<sem::ProtocolId, mir::Convention>> evidence;
    sem::TypeId result = actual;
    SourceSpan declared;
    std::string callee_name;
    switch (info(call).resolution) {
    case sem::Resolution::Function: {
        const auto& callee = sem_.functions[info(call).target];
        declared = callee.span;
        callee_name = callee.qualified_name;
        if (callee.closure || callee.inline_handler) {
            reject("E0296", "a closure cannot be the callee of a tail call yet",
                   {{callee.span, "closure declared here"}},
                   {"a closure's environment is an extra argument its caller does not have"});
            return true;
        }
        if (callee.requirement && sem_.protocols[callee.requirement.value].effect) {
            reject("E0296", "an effect operation cannot be the callee of a tail call");
            return true;
        }
        if (callee.coroutine()) {
            reject("E0296",
                   "'" + callee.qualified_name +
                       "' is async, a generator or uses a suspending effect: calling it makes "
                       "a frame instead of running it, so it cannot be a tail callee",
                   {{callee.span, "declared here"}});
            return true;
        }
        if (callee.stdcall) {
            reject("E0296", "a tail call cannot enter a stdcall function");
        }
        if (callee.external && callee.variadic) {
            reject("E0296", "a variadic C function cannot be the callee of a tail call",
                   {{callee.span, "declared here"}});
            return true;
        }
        if (callee.gpu_entry) {
            return true;
        }
        if (!become_signature_) {
            return true;
        }
        for (const auto& parameter : become_signature_->parameters) {
            parameters.push_back({parameter.type, parameter.convention});
        }
        for (const auto& entry : callee.evidence) {
            if (entry.row || entry.owned) {
                reject("E0296",
                       "a callee with an effect variable or owned evidence cannot be the "
                       "callee of a tail call",
                       {{callee.span, "declared here"}});
                return true;
            }
            evidence.emplace_back(entry.effect, entry.convention);
        }
        result = become_signature_->result;
        break;
    }
    case sem::Resolution::IndirectCall: {
        auto value_type = info(node(call).callee()).type;
        if (!value_type || sem_.types[value_type].kind != sem::TypeKind::Function) {
            return true;
        }
        const auto signature = sem_.types.function(value_type);
        callee_name = "this function value";
        if (signature.stdcall) {
            reject("E0296", "a tail call cannot enter a stdcall function");
        }
        if (signature.variadic) {
            reject("E0296", "a variadic function value cannot be the callee of a tail call");
            return true;
        }
        if (signature.evidence || signature.row) {
            reject("E0297",
                   "a function value that uses effects takes erased handlers, so its "
                   "signature differs from its caller's",
                   {}, {"call a named function that uses the same effects instead"});
            return true;
        }
        for (size_t i = 0; i < signature.parameters.size(); ++i) {
            parameters.push_back({signature.parameters[i], signature.convention(i)});
        }
        result = signature.result;
        break;
    }
    case sem::Resolution::DynamicCall:
        reject("E0296", "a call through 'any' cannot be a tail call yet", {},
               {"its witness takes the receiver as an erased reference, which its caller "
                "does not have"});
        return true;
    case sem::Resolution::CallableCall:
        reject("E0296", "a call through a callable bound or an erased callable cannot be a "
                        "tail call yet");
        return true;
    default:
        reject("E0296", "'become' needs a call to a function, a method or a function value");
        return true;
    }

    // E0297: the same lowered signature, so the callee can take over the caller's frame.
    auto describe = [&](const std::vector<Entry>& entries,
                        const std::vector<std::pair<sem::ProtocolId, mir::Convention>>& uses,
                        sem::TypeId returns) {
        std::string text = "(";
        for (size_t i = 0; i < entries.size(); ++i) {
            text += (i ? ", " : "") + std::string(convention_word(entries[i].convention)) +
                    type_name(entries[i].type);
        }
        text += ") -> " + type_name(returns);
        if (!uses.empty()) {
            text += " uses ";
            for (size_t i = 0; i < uses.size(); ++i) {
                text += (i ? ", " : "") + sem_.protocols[uses[i].first.value].name;
            }
        }
        return text;
    };
    std::vector<Entry> own;
    for (const auto& parameter : caller.parameters) {
        own.push_back({parameter.type, parameter.convention});
    }
    std::vector<std::pair<sem::ProtocolId, mir::Convention>> own_evidence;
    for (const auto& entry : caller.evidence) {
        own_evidence.emplace_back(entry.effect, entry.convention);
    }
    std::string difference;
    if (parameters.size() != own.size()) {
        difference = "the callee takes " + std::to_string(parameters.size()) +
                     " parameters (receiver included), the caller " + std::to_string(own.size());
    }
    for (size_t i = 0; difference.empty() && i < parameters.size(); ++i) {
        if (parameters[i].type != own[i].type || parameters[i].convention != own[i].convention) {
            difference = "parameter " + std::to_string(i + 1) + " is '" +
                         convention_word(parameters[i].convention) + type_name(parameters[i].type) +
                         "' in the callee and '" + convention_word(own[i].convention) +
                         type_name(own[i].type) + "' in the caller";
        }
    }
    if (difference.empty() && result != expected) {
        difference = "the callee returns '" + type_name(result) + "', the caller '" +
                     type_name(expected) + "'";
    }
    if (difference.empty() && evidence != own_evidence) {
        difference = "the callee and the caller use different effects; each uses clause is "
                     "passed as hidden parameters";
    }
    if (!difference.empty()) {
        std::vector<Label> labels;
        if (declared.end) {
            labels.push_back({declared, "callee declared here"});
        }
        labels.push_back({caller.span, "caller declared here"});
        reject("E0297",
               "a tail call's callee must have its caller's signature (labels and defaults "
               "aside)",
               std::move(labels),
               {difference, "callee: " + describe(parameters, evidence, result),
                "caller: " + describe(own, own_evidence, expected)});
    }
    return true;
}
} // namespace yugo::detail
