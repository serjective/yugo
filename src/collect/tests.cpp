#include "collect.h"
#include <functional>

namespace yugo::detail {
namespace {
bool test_attribute(const Compilation& c, NodeId attribute) {
    return c.atoms.get(c.ast[attribute].name) == "test";
}
}
void Collector::collect_tests() {
    for (auto id : declarations_) {
        const auto syntax = node(id);
        if (syntax.kind == NodeKind::Function) {
            if (syntax.attributes.count) {
                test_declaration(id);
            }
            continue;
        }
        if (!nested_kind(syntax.kind)) {
            continue;
        }
        const auto members_span = c_.ast.children(id);
        const std::vector<NodeId> members(members_span.begin(), members_span.end());
        for (auto member : members) {
            if (node(member).kind != NodeKind::Function || !node(member).attributes.count) {
                continue;
            }
            for (auto attribute : c_.ast.children(node(member).attributes)) {
                if (test_attribute(c_, attribute)) {
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0246",
                         "a test is a free function, not a member of '" + name(syntax.name) + "'",
                         node(attribute).span,
                         {},
                         {"move it out of '" + name(syntax.name) + "'"},
                         {}});
                    break;
                }
            }
        }
    }
}
void Collector::test_declaration(NodeId id) {
    const auto syntax = node(id);
    const auto attributes_span = c_.ast.children(syntax.attributes);
    const std::vector<NodeId> attributes(attributes_span.begin(), attributes_span.end());
    NodeId attribute;
    for (auto candidate : attributes) {
        if (!test_attribute(c_, candidate)) {
            continue;
        }
        if (!attribute) {
            attribute = candidate;
            continue;
        }
        c_.diagnostics.emit({Severity::Error,
                             "E0246",
                             "a function is marked as a test once",
                             node(candidate).span,
                             {{node(attribute).span, "first marked here"}},
                             {},
                             {}});
    }
    if (!attribute) {
        return;
    }
    const auto marked = Label{node(attribute).span, "marked as a test here"};
    bool valid = true;
    auto invalid = [&](SourceSpan span, std::string message, std::vector<std::string> notes = {},
                       std::vector<FixIt> fixes = {}, std::vector<Label> labels = {}) {
        labels.push_back(marked);
        c_.diagnostics.emit({Severity::Error, "E0246", std::move(message), span, std::move(labels),
                             std::move(notes), std::move(fixes)});
        valid = false;
    };
    auto spelled = [&](NodeId at) {
        const auto& named = node(at);
        auto length = static_cast<uint32_t>(name(named.name).size());
        return SourceSpan{named.span.file, named.name_offset, named.name_offset + length};
    };
    const auto declared = spelled(id);
    sem::Test test;
    test.attribute = attribute;
    test.span = declared;
    std::optional<NodeId> traps_argument, skip_argument;
    const auto arguments_span = c_.ast.children(attribute);
    const std::vector<NodeId> arguments(arguments_span.begin(), arguments_span.end());
    for (auto argument : arguments) {
        const auto& written = node(argument);
        auto label = name(written.name);
        if (label.empty()) {
            invalid(written.span, "a test argument is labelled", {"label it 'traps:' or 'skip:'"});
            continue;
        }
        auto label_span = spelled(argument);
        if (label != "traps" && label != "skip") {
            std::vector<FixIt> fixes;
            if (label.starts_with("trap")) {
                fixes.push_back({label_span, "traps", true});
            } else if (label.starts_with("skip")) {
                fixes.push_back({label_span, "skip", true});
            }
            invalid(label_span, "unknown test argument '" + label + "'",
                    {"a test takes 'traps:' (an expected trap message) or 'skip:' (a reason)"},
                    std::move(fixes));
            continue;
        }
        auto& previous = label == "traps" ? traps_argument : skip_argument;
        if (previous) {
            invalid(written.span, "'" + label + ":' is given once", {}, {},
                    {{node(*previous).span, "first given here"}});
            continue;
        }
        previous = argument;
        const auto& value = node(written.operand());
        if (value.kind != NodeKind::String) {
            invalid(value.span, "'" + label + ":' takes a string literal");
            continue;
        }
        auto text = name(value.name);
        if (label == "skip" && text.empty()) {
            invalid(value.span, "a skipped test gives a reason");
            continue;
        }
        (label == "traps" ? test.traps : test.skip) = std::move(text);
    }
    if (syntax.generics.count) {
        invalid(node(c_.ast.children(syntax.generics).front()).span,
                "a test cannot have generic parameters");
    } else if (syntax.constraints.count) {
        invalid(node(c_.ast.children(syntax.constraints).front()).span,
                "a test cannot have a where clause");
    }
    if (syntax.children.count) {
        invalid(node(c_.ast.children(id).front()).span, "a test takes no parameters",
                {"the runner calls tests without arguments"});
    }
    if (syntax.modifiers & Async) {
        invalid(declared, "async tests are not supported yet",
                {"run the future with task.block_on inside a synchronous test"});
    } else if (syntax.marks & Generator) {
        invalid(declared, "a generator cannot be a test");
    } else if (syntax.modifiers & CompileTime) {
        invalid(declared, "a const function cannot be a test");
    }
    if (name(syntax.name) == "main") {
        invalid(declared, "'main' cannot be a test");
    }
    auto found = sem_.names.find(qualified_name(id));
    if (found == sem_.names.end() || sem_.functions[found->second.value].syntax != id) {
        return;
    }
    const auto& function = sem_.functions[found->second.value];
    if (function.external || function.exported) {
        invalid(declared, std::string("a test cannot have C linkage (@") +
                              (function.external ? "extern" : "export") + ")");
    } else if (function.unsafe) {
        invalid(declared, "a test cannot be an unsafe function",
                {"declare it 'safe func' and put unsafe operations in an unsafe block"});
    }
    if (function.poisoned) {
        return;
    }
    const auto void_type = sem::builtin(mir::Builtin::Void);
    if (function.result != void_type && name(syntax.name) != "main") {
        const auto& result = sem_.types[function.result];
        bool shaped = result.kind == sem::TypeKind::Enum &&
                      sem_.types.enumeration(function.result).family == mir::EnumFamily::Result;
        if (shaped) {
            auto ok = sem_.types.enumeration(function.result).variants.front().payload;
            shaped = sem_.types.record(ok).fields.front().type == sem_.types.tuple({});
        }
        if (!shaped) {
            invalid(syntax.return_type() ? node(syntax.return_type()).span : declared,
                    "a test returns nothing or Result<(), E>", {"a returned .err fails the test"});
        }
        test.returns_result = true;
    }
    if (!valid) {
        return;
    }
    test.function = found->second;
    test.entry = found->second;
    test.name = function.qualified_name;
    test.registered = c_.source_modules[source_module(id).value].root_package;
    if (sem_.tests.size() >= 65536) {
        error(id, "E0900", "test count exceeds the limit of 65536");
        return;
    }
    sem_.tests.push_back(std::move(test));
}
void Collector::synthesize_test_runner() {
    std::vector<size_t> registered;
    for (size_t i = 0; i < sem_.tests.size(); ++i) {
        if (sem_.tests[i].registered) {
            registered.push_back(i);
        }
    }
    if (registered.empty()) {
        return;
    }
    auto helper = [&](std::string_view spelling) {
        auto found = sem_.names.find("test." + std::string(spelling));
        return found == sem_.names.end() ? sem::FunctionId{} : found->second;
    };
    const auto report = helper("runner_report"), selected = helper("runner_selected"),
               unknown = helper("runner_unknown");
    if (!report || !selected || !unknown) {
        c_.diagnostics.emit({Severity::Error,
                             "E0246",
                             "the module 'test' does not provide the test runner",
                             sem_.tests[registered.front()].span,
                             {},
                             {"a module named 'test' in an -I search root shadows the standard "
                              "one; rename it"},
                             {}});
        return;
    }
    SourceSpan where;
    auto add = [&](Node n) {
        n.span = where;
        auto result = c_.ast.add(std::move(n));
        sem_.info.resize(c_.ast.size());
        return result;
    };
    auto call = [&](sem::FunctionId target, std::vector<NodeId> values) {
        std::vector<NodeId> arguments;
        for (auto value : values) {
            Node argument{NodeKind::Argument, where};
            argument.set_operand(value);
            arguments.push_back(add(std::move(argument)));
        }
        Node callee{NodeKind::Name, where};
        callee.name = c_.atoms.intern("$test_runner");
        Node invocation{NodeKind::Call, where};
        invocation.set_callee(add(std::move(callee)));
        invocation.children = c_.ast.list(arguments);
        auto result = add(std::move(invocation));
        iteration_callees_[result.value] = target;
        return result;
    };
    auto integer = [&](uint64_t value) {
        auto result = add(Node{NodeKind::Integer, where});
        synthesized_literals_[result.value] = value;
        return result;
    };
    auto block = [&](std::vector<NodeId> statements) {
        Node n{NodeKind::Block, where};
        n.children = c_.ast.list(statements);
        return add(std::move(n));
    };
    auto returning = [&](NodeId value) {
        Node n{NodeKind::Return, where};
        n.set_operand(value);
        return add(std::move(n));
    };
    auto function = [&](std::string spelling, NodeId body, std::vector<NodeId> parameters = {}) {
        Node result_type{NodeKind::Type, where};
        result_type.name = c_.atoms.intern("Int");
        Node n{NodeKind::Function, where};
        n.name = c_.atoms.intern(spelling);
        n.name_offset = where.begin;
        n.children = c_.ast.list(parameters);
        n.set_return_type(add(std::move(result_type)));
        n.set_body(body);
        auto id = add(std::move(n));
        signed_function(id, {});
        auto found = sem_.names.find(qualified_name(id));
        if (found == sem_.names.end() || sem_.functions[found->second.value].syntax != id) {
            return sem::FunctionId{};
        }
        sem_.functions[found->second.value].program_wide = true;
        return found->second;
    };
    std::vector<NodeId> bodies;
    for (auto index : registered) {
        auto& test = sem_.tests[index];
        where = test.span;
        if (test.returns_result) {
            auto spelling = name(node(sem_.functions[test.function.value].syntax).name);
            auto wrapper = function(spelling + "$report",
                                    block({returning(call(report, {call(test.function, {})}))}));
            if (!wrapper) {
                return;
            }
            test.entry = wrapper;
            bodies.push_back(block({returning(call(wrapper, {}))}));
        } else {
            Node statement{NodeKind::ExpressionStatement, where};
            statement.set_operand(call(test.function, {}));
            bodies.push_back(block({add(std::move(statement)), returning(integer(0))}));
        }
    }
    // A flat switch over thousands of tests exceeds per-function analysis budgets.
    constexpr size_t fan = 64;
    size_t functions = 0;
    auto index_parameter = [&] {
        Node type{NodeKind::Type, where};
        type.name = c_.atoms.intern("Int");
        Node parameter{NodeKind::Parameter, where};
        parameter.name = c_.atoms.intern("index");
        parameter.label = c_.atoms.intern("_");
        parameter.name_offset = where.begin;
        parameter.set_annotation(add(std::move(type)));
        return add(std::move(parameter));
    };
    auto index_name = [&] {
        Node n{NodeKind::Name, where};
        n.name = c_.atoms.intern("index");
        return add(std::move(n));
    };
    std::function<sem::FunctionId(size_t, size_t)> dispatch = [&](size_t lo,
                                                                  size_t hi) -> sem::FunctionId {
        std::vector<NodeId> arms;
        if (hi - lo <= fan) {
            for (auto position = lo; position < hi; ++position) {
                where = sem_.tests[registered[position]].span;
                Node pattern{NodeKind::PatternLiteral, where};
                pattern.set_operand(integer(position));
                Node arm{NodeKind::SwitchArm, where};
                arm.children = c_.ast.list({add(std::move(pattern))});
                arm.set_body(bodies[position]);
                arms.push_back(add(std::move(arm)));
            }
        } else {
            auto size = (hi - lo + fan - 1) / fan;
            for (auto first = lo; first < hi; first += size) {
                auto last = std::min(hi, first + size);
                auto child = dispatch(first, last);
                if (!child) {
                    return {};
                }
                where = sem_.tests[registered[first]].span;
                Node range{NodeKind::PatternRange, where};
                range.op = TokenKind::RangeOpen;
                range.set_lhs(integer(first));
                range.set_rhs(integer(last));
                Node arm{NodeKind::SwitchArm, where};
                arm.children = c_.ast.list({add(std::move(range))});
                arm.set_body(block({returning(call(child, {index_name()}))}));
                arms.push_back(add(std::move(arm)));
            }
        }
        where = sem_.tests[registered[lo]].span;
        Node fallback{NodeKind::SwitchArm, where};
        fallback.set_body(block({returning(call(unknown, {}))}));
        arms.push_back(add(std::move(fallback)));
        Node selection{NodeKind::Switch, where};
        selection.set_operand(index_name());
        selection.children = c_.ast.list(arms);
        return function("main$tests$" + std::to_string(++functions),
                        block({add(std::move(selection))}), {index_parameter()});
    };
    auto root = dispatch(0, registered.size());
    if (!root) {
        return;
    }
    where = sem_.tests[registered.front()].span;
    if (auto dispatcher =
            function("main$tests", block({returning(call(root, {call(selected, {})}))}), {})) {
        sem_.main = dispatcher;
    }
}
}
