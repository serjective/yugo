#include "collect.h"
#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdlib>
#include <limits>
#include <unordered_set>

namespace yugo::detail {
uint32_t Collector::local(Atom atom) const {
    for (auto scope = scopes_.rbegin(); scope != scopes_.rend(); ++scope) {
        if (scope->constants.contains(atom.value)) {
            return 0;
        }
        auto found = scope->find(atom.value);
        if (found != scope->end()) {
            return found->second;
        }
    }
    return 0;
}
void Collector::deferred_binding(NodeId id) {
    auto syntax = node(id);
    if (syntax.binding_pattern()) {
        error(id, "E0847", "a declaration without an initializer binds a single name");
        return;
    }
    if (!syntax.annotation()) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0847",
             "a declaration without an initializer needs a type",
             node(id).span,
             {},
             {"write the type, as in 'let " + name(syntax.name) + ": T', or give it a value"},
             {}});
        info(id).target = add_local(id, syntax.name, {}, syntax.marks & Mutable);
        return;
    }
    auto type = resolve_type(syntax.annotation());
    if (type == builtin(mir::Builtin::Void) || type == builtin(mir::Builtin::Never)) {
        error(id, "E0203", "a binding cannot store Void or Never");
        type = {};
    } else if (type && sem_.types.scoped(type)) {
        c_.diagnostics.emit({Severity::Error,
                             "E0847",
                             "a view binding needs its initializer",
                             node(id).span,
                             {},
                             {"a view's lifetime starts where it is borrowed; declare it there"},
                             {}});
        type = {};
    }
    info(id).type = type;
    bool mutable_local = syntax.marks & Mutable;
    info(id).target = add_local(id, syntax.name, type, mutable_local);
    auto& local = sem_.functions[function_.value].locals[info(id).target];
    local.single_initialization = !mutable_local;
    local.deferred = true;
}
uint32_t Collector::add_local(NodeId id, Atom atom, sem::TypeId type, bool mut,
                              mir::Convention convention, bool parameter) {
    if (generic_parameter(atom) && !extent_binders_.contains(id.value)) {
        error(id, "E0250", "a value binding cannot shadow a generic parameter");
    }
    if (type && convention == mir::Convention::Owned && !sem_.types.sized(type)) {
        error(id, "E0257", "an unsized binding requires a reference or owner");
    }
    auto& scope = scopes_.back();
    if (scope.constants.contains(atom.value) || scope.builders.contains(atom.value)) {
        error(id, "E0202", "binding conflicts with a constant in this scope");
    }
    if (auto previous = scope.find(atom.value); previous != scope.end() && name(atom) != "_") {
        auto& earlier = sem_.functions[function_.value].locals[previous->second];
        c_.diagnostics.emit({Severity::Error,
                             "E0202",
                             "duplicate binding '" + name(atom) + "'",
                             node(id).span,
                             {{earlier.span, "previous binding is here"}},
                             {},
                             {}});
    }
    auto& function = sem_.functions[function_.value];
    auto index = static_cast<uint32_t>(function.locals.size());
    function.locals.push_back({atom, type, node(id).span, mut, convention, parameter});
    if (name(atom) != "_") {
        scope[atom.value] = index;
    }
    function.bindings[id.value] = index;
    return index;
}
void Collector::check_assignment_target(NodeId id) {
    c_value_access(node(id).lhs());
    const auto syntax = node(id);
    mark_written(syntax.lhs());
    if (syntax.op == TokenKind::Equal) {
        subscript_assignment(syntax.lhs());
    }
    bool builder_field = info(syntax.lhs()).resolution == sem::Resolution::BuilderField;
    bool deferred_let = syntax.op == TokenKind::Equal &&
                        node(syntax.lhs()).kind == NodeKind::Name &&
                        info(syntax.lhs()).resolution == sem::Resolution::Local &&
                        sem_.functions[function_.value].locals[info(syntax.lhs()).target].deferred;
    auto lhs = node(syntax.lhs());
    bool out_slot = syntax.op == TokenKind::Equal && lhs.kind == NodeKind::Member &&
                    info(syntax.lhs()).resolution == sem::Resolution::Field && lhs.base() &&
                    node(lhs.base()).kind == NodeKind::Name &&
                    info(lhs.base()).resolution == sem::Resolution::Local &&
                    sem_.functions[function_.value].locals[info(lhs.base()).target].convention ==
                        mir::Convention::Out;
    builder_field = builder_field || deferred_let || out_slot;
    // Replacing the whole receiver destroys the old value, which runs this deinit again.
    const auto& current = sem_.functions[function_.value];
    if (syntax.op == TokenKind::Equal && current.syntax &&
        node(current.syntax).kind == NodeKind::Deinit && lhs.kind == NodeKind::Name &&
        name(lhs.name) == "self" && info(syntax.lhs()).resolution == sem::Resolution::Local &&
        current.locals[info(syntax.lhs()).target].parameter) {
        c_.diagnostics.emit({Severity::Error,
                             "E0285",
                             "deinit cannot replace self: destroying the old value would run "
                             "this deinit again",
                             node(syntax.lhs()).span,
                             {},
                             {"assign or reset the fields of self instead"},
                             {}});
    }
    if (builder_field && syntax.op != TokenKind::Equal && !info(syntax.lhs()).writable) {
        error(id, "E0355", "an immutable builder field permits only its first initialization");
    }
    if (info(syntax.lhs()).resolution == sem::Resolution::ColumnRow) {
        column_parts_.insert(syntax.lhs().value);
        if (growable_columns(info(node(column_row_node(syntax.lhs())).base()).type) &&
            syntax.op == TokenKind::Equal) {
            auto row = column_row_node(syntax.lhs());
            if (auto view = sem_.column_iteration_views.find(row.value);
                view != sem_.column_iteration_views.end()) {
                view->second.enabled = false;
            }
            sem_.column_row_writes[syntax.lhs().value] = column_accessors(syntax.lhs(), true);
        }
        if (syntax.op != TokenKind::Equal) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0362",
                                 "a row of core.FixedColumns is assigned whole only with '='",
                                 node(syntax.lhs()).span,
                                 {},
                                 {"update its fields (`c[i].f += x`), or copy the row, change "
                                  "it and assign it back"},
                                 {}});
            return;
        }
    }
    bool swizzle = info(syntax.lhs()).resolution == sem::Resolution::Swizzle;
    bool row = info(syntax.lhs()).resolution == sem::Resolution::ColumnRow;
    if (swizzle && repeated_lane(syntax.lhs())) {
        c_.diagnostics.emit({Severity::Error,
                             "E0206",
                             "swizzle '" + name(node(syntax.lhs()).name) +
                                 "' names a lane twice; an assignment writes each lane once",
                             node(syntax.lhs()).span,
                             {},
                             {"assign lanes one at a time to repeat a value"},
                             {}});
    } else if ((!info(syntax.lhs()).place && !swizzle && !row) ||
               (!info(syntax.lhs()).writable && !builder_field)) {
        Diagnostic diagnostic{
            Severity::Error,
            "E0206",
            "assignment requires mutable storage",
            node(syntax.lhs()).span,
            {},
            {info(syntax.lhs()).place || swizzle || row
                 ? "declare the owning binding with 'var' to allow mutation"
                 : "assign to a variable, writable field, subscript or dereference"},
            {}};
        if (info(syntax.lhs()).resolution == sem::Resolution::Local) {
            diagnostic.labels.push_back(
                {sem_.functions[function_.value].locals[info(syntax.lhs()).target].span,
                 "binding is declared here"});
        } else if (info(syntax.lhs()).resolution == sem::Resolution::Global) {
            diagnostic.labels.push_back(
                {sem_.globals[info(syntax.lhs()).target].span, "global is declared here"});
            diagnostic.notes = {"a global var permits replacement inside an unsafe context; "
                                "use an immutable Mutex binding for safe shared mutation"};
        }
        auto projection = syntax.lhs();
        while (info(projection).resolution != sem::Resolution::Pointer &&
               (node(projection).kind == NodeKind::Member ||
                node(projection).kind == NodeKind::Index) &&
               node(projection).base()) {
            projection = node(projection).base();
        }
        explain_subscript_write(syntax.lhs(), diagnostic);
        if (info(projection).resolution == sem::Resolution::Pointer) {
            auto base = node(projection).kind == NodeKind::Unary ? node(projection).operand()
                                                                 : node(projection).base();
            auto type = info(base).type;
            if (sem_.types[type].kind == sem::TypeKind::Pointer &&
                !sem_.types.pointer(type).writable) {
                diagnostic.notes = {"writing through a raw pointer requires '*mut T'; "
                                    "changing the pointer binding to 'var' only permits "
                                    "rebinding the address"};
            }
        }
        c_.diagnostics.emit(std::move(diagnostic));
    }
}

void Collector::check_tuple_assignment(NodeId id) {
    const auto syntax = node(id);
    if (syntax.op != TokenKind::Equal) {
        error(id, "E0288", "tuple assignment supports only '='");
        return;
    }
    auto discard = [&](NodeId target) {
        return node(target).kind == NodeKind::Name && name(node(target).name) == "_";
    };
    std::vector<NodeId> targets;
    std::function<sem::TypeId(NodeId)> target_type = [&](NodeId target) -> sem::TypeId {
        if (discard(target)) {
            return {};
        }
        if (node(target).kind != NodeKind::Tuple) {
            targets.push_back(target);
            return expression(target);
        }
        std::vector<sem::TypeId> fields;
        bool complete = true;
        for (auto child : c_.ast.children(target)) {
            auto field = target_type(child);
            complete &= bool(field);
            fields.push_back(field);
        }
        return info(target).type = complete ? sem_.types.tuple(fields) : sem::TypeId{};
    };
    target_type(syntax.lhs());
    std::function<sem::TypeId(NodeId, NodeId)> value_type = [&](NodeId target,
                                                                NodeId value) -> sem::TypeId {
        if (node(target).kind == NodeKind::Tuple && node(value).kind == NodeKind::Tuple &&
            c_.ast.children(target).size() == c_.ast.children(value).size()) {
            auto left = c_.ast.children(target), right = c_.ast.children(value);
            std::vector<sem::TypeId> fields;
            for (size_t i = 0; i < left.size(); ++i) {
                auto field = value_type(left[i], right[i]);
                if (!field) {
                    return {};
                }
                if (field == builtin(mir::Builtin::Void)) {
                    error(right[i], "E0203", "tuple elements cannot have type Void");
                    return {};
                }
                fields.push_back(field);
            }
            return info(value).type = sem_.types.tuple(fields);
        }
        auto result = expression(value, discard(target) ? sem::TypeId{} : info(target).type);
        require_owned(value);
        return result;
    };
    auto actual = value_type(syntax.lhs(), syntax.rhs());
    if (!actual) {
        return;
    }
    info(id).type = actual;
    std::function<void(NodeId, sem::TypeId)> check = [&](NodeId target, sem::TypeId type) {
        if (discard(target)) {
            info(target).type = type;
            return;
        }
        if (node(target).kind == NodeKind::Tuple) {
            if (sem_.types[type].kind != sem::TypeKind::Tuple ||
                sem_.types.record(type).fields.size() != c_.ast.children(target).size()) {
                error(target, "E0288",
                      "tuple assignment target and value must have the same shape");
                return;
            }
            info(target).type = type;
            auto fields = sem_.types.record(type).fields;
            auto children = c_.ast.children(target);
            for (size_t i = 0; i < children.size(); ++i) {
                check(children[i], fields[i].type);
            }
            return;
        }
        mismatch(target, info(target).type, type);
        Node leaf{NodeKind::Assign, node(target).span};
        leaf.op = TokenKind::Equal;
        leaf.set_lhs(target);
        check_assignment_target(c_.ast.add(leaf));
    };
    check(syntax.lhs(), actual);
    // Canonical paths, sorted once: adjacent prefix paths identify definite overlap.
    // Dynamic indices get unique tokens; their runtime aliases follow sequential stores.
    using Path = std::vector<uint64_t>;
    std::function<std::optional<Path>(NodeId)> path = [&](NodeId target) -> std::optional<Path> {
        const auto syntax = node(target);
        const auto data = info(target);
        if (syntax.kind == NodeKind::Name && (data.resolution == sem::Resolution::Local ||
                                              data.resolution == sem::Resolution::Global ||
                                              data.resolution == sem::Resolution::Capture)) {
            return Path{static_cast<uint64_t>(data.resolution), data.target};
        }
        if (data.resolution == sem::Resolution::Lane) {
            auto base = path(syntax.base());
            if (!base) {
                return {};
            }
            base->push_back(uint64_t{1} << 60);
            if (syntax.kind == NodeKind::Member || node(syntax.rhs()).kind == NodeKind::Integer) {
                base->push_back(uint64_t{2} << 60);
                base->push_back(syntax.kind == NodeKind::Member ? data.target
                                                                : info(syntax.rhs()).integer);
            } else {
                base->push_back((uint64_t{3} << 60) | target.value);
            }
            return base;
        }
        if ((syntax.kind == NodeKind::Member && data.resolution == sem::Resolution::Field) ||
            (syntax.kind == NodeKind::Index && data.resolution == sem::Resolution::None)) {
            auto base = path(syntax.base());
            if (!base) {
                return {};
            }
            if (syntax.kind == NodeKind::Member) {
                base->push_back((uint64_t{1} << 60) | data.target);
            } else if (node(syntax.rhs()).kind == NodeKind::Integer) {
                base->push_back(uint64_t{2} << 60);
                base->push_back(info(syntax.rhs()).integer);
            } else {
                base->push_back((uint64_t{3} << 60) | target.value);
            }
            return base;
        }
        return {};
    };
    std::vector<std::pair<Path, NodeId>> places;
    for (auto target : targets) {
        if (info(target).resolution == sem::Resolution::Swizzle) {
            if (auto base = path(node(target).base())) {
                base->push_back(uint64_t{1} << 60);
                base->push_back(uint64_t{2} << 60);
                for (uint64_t i = 0; i < info(target).integer; ++i) {
                    auto lane = *base;
                    lane.push_back((info(target).target >> (2 * i)) & 3);
                    places.emplace_back(std::move(lane), target);
                }
            }
        } else if (auto p = path(target)) {
            places.emplace_back(std::move(*p), target);
        }
    }
    std::sort(places.begin(), places.end(),
              [](const auto& a, const auto& b) { return a.first < b.first; });
    for (size_t i = 1; i < places.size(); ++i) {
        const auto& previous = places[i - 1].first;
        const auto& current = places[i].first;
        if (previous.size() <= current.size() &&
            std::equal(previous.begin(), previous.end(), current.begin())) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0288",
                                 "tuple assignment targets overlap",
                                 node(places[i].second).span,
                                 {{node(places[i - 1].second).span, "overlapping target"}},
                                 {},
                                 {}});
        }
    }
}

bool Collector::block(NodeId id, bool nested) {
    if (nested) {
        scopes_.emplace_back();
    }
    if (auto alias = row_alias_blocks_.find(id.value); alias != row_alias_blocks_.end()) {
        scopes_.back().rows[alias->second.first.value] = alias->second.second;
    }
    bool returns = false;
    auto child_span = c_.ast.children(id);
    std::vector<NodeId> statements(child_span.begin(), child_span.end());
    NodeId diverging;
    bool reported = false;
    for (auto statement : statements) {
        if (diverging && !reported) {
            reported = true;
            unreachable(diverging, statement, statements.back());
        }
        // Still type-check dead code, but it cannot determine an opaque result.
        bool exits;
        if (auto opaque = sem_.functions[function_.value].opaque_result; diverging && opaque) {
            auto& result = sem_.types.opaque(opaque);
            auto previous = result.implementation;
            auto first = result.first_return;
            result.implementation = {};
            exits = check_statement(statement);
            result.implementation = previous;
            result.first_return = first;
        } else {
            exits = check_statement(statement);
        }
        info(statement).no_completion = diverges(statement);
        returns = returns || exits ||
                  (node(statement).kind != NodeKind::Break &&
                   node(statement).kind != NodeKind::Continue && diverges(statement));
        if (!diverging && diverges(statement)) {
            diverging = statement;
        }
    }
    if (nested) {
        scopes_.pop_back();
    }
    return returns;
}
bool Collector::check_statement(NodeId id) {
    auto syntax = node(id);
    if ((syntax.modifiers & CompileTime) &&
        (syntax.kind == NodeKind::If || syntax.kind == NodeKind::For)) {
        return static_region(id);
    }
    if (syntax.kind == NodeKind::ProofBlock ||
        (syntax.kind == NodeKind::Binding && (syntax.modifiers & Ghost))) {
        return false;
    }
    switch (syntax.kind) {
    case NodeKind::Constant:
        constant_binding_declaration(id);
        return false;
    case NodeKind::Binding: {
        if (!syntax.initializer()) {
            deferred_binding(id);
            break;
        }
        auto initializer = node(syntax.initializer());
        if (initializer.kind == NodeKind::Directive && name(initializer.name) == "builder") {
            builder_declaration(id);
            break;
        }
        auto expected = resolve_binding_type(syntax);
        auto outer_initializer = annotated_initializer_;
        annotated_initializer_ = syntax.annotation() ? syntax.initializer() : NodeId{};
        auto actual = expression(syntax.initializer(), expected);
        annotated_initializer_ = outer_initializer;
        require_owned(syntax.initializer());
        value_mismatch(syntax.initializer(), expected, actual);
        if (actual && actual == sem::builtin(mir::Builtin::Void)) {
            error(id, "E0203", "a binding cannot store Void");
        }
        info(id).type = expected ? expected : actual;
        if (info(id).type == builtin(mir::Builtin::Never)) {
            bool conditional = !expected && (initializer.kind == NodeKind::IfExpression ||
                                             initializer.kind == NodeKind::SwitchExpression);
            error(conditional ? syntax.initializer() : id, conditional ? "E0237" : "E0203",
                  "Never has no stored value; annotate a storable binding type or "
                  "write the terminating call as a statement");
            // Retain the names for recovery without inventing a Never storage slot.
            info(id).type = {};
            if (auto pattern = syntax.binding_pattern()) {
                PatternNames names;
                declare_unchecked_names(pattern, names);
            } else {
                info(id).target = add_local(id, syntax.name, {}, syntax.marks & Mutable);
            }
            return true;
        }
        if (auto pattern = syntax.binding_pattern()) {
            auto matched = info(id).type;
            if (!matched) {
                PatternNames names;
                declare_unchecked_names(pattern, names);
                break;
            }
            auto mode = MatchMode::Consume;
            if (sem_.types[matched].kind == sem::TypeKind::Reference &&
                node(pattern).kind != NodeKind::PatternWildcard) {
                auto view = sem_.types.pointer(matched);
                mode = view.writable ? MatchMode::Inout : MatchMode::Borrow;
                matched = view.element;
            }
            info(id).integer = static_cast<uint64_t>(mode);
            PatternNames names;
            names.structural = true;
            names.subject = syntax.initializer();
            check_pattern(pattern, matched, mode, names);
            declare_unchecked_names(pattern, names);
            for (auto bound : names.declared) {
                sem_.functions[function_.value].locals[bound.local].group = id.value;
            }
        } else {
            auto type = info(id).type;
            if (type && sem_.types.scoped(type) && (syntax.marks & Mutable) &&
                !cfg::rebindable_view(sem_.types, type) &&
                !cfg::addressable_views(sem_.types, type)) {
                error(id, "E0217", "resource guards require 'let' bindings");
            }
            info(id).target = add_local(id, syntax.name, type, syntax.marks & Mutable);
        }
        break;
    }
    case NodeKind::Assign: {
        if (node(syntax.lhs()).kind == NodeKind::Tuple) {
            check_tuple_assignment(id);
            break;
        }
        auto lhs = expression(syntax.lhs());
        auto compound = assignment_operator_kind(syntax.op);
        auto scalar = compound && !(known_lanes(lhs) && literal_vector(syntax.rhs()))
                          ? scalar_context(*compound, lhs)
                          : sem::TypeId{};
        auto rhs = expression(syntax.rhs(), scalar ? scalar : lhs);
        std::optional<sem::TypeId> lanewise;
        if (syntax.op != TokenKind::Equal && lhs && rhs) {
            lanewise = vector_operator(id, syntax.op, lhs, rhs);
        }
        bool user_operator = !lanewise && syntax.op != TokenKind::Equal && lhs &&
                             !sem_.types.integer(lhs) && !sem_.types.floating(lhs) &&
                             !numeric_family(lhs).any();
        if (!user_operator) {
            require_owned(syntax.rhs());
        }
        bool scaled = user_operator && compound && scalar_form(*compound) && rhs && lhs != rhs &&
                      user_operand(lhs);
        if (!scaled && !lanewise) {
            if (compound) {
                mismatch(syntax.rhs(), lhs, rhs);
            } else {
                value_mismatch(syntax.rhs(), lhs, rhs);
            }
        }
        check_assignment_target(id);
        if (user_operator && lhs == rhs) {
            auto in_place = assignment_operator_kind(syntax.op);
            auto plain = in_place ? std::optional(plain_form(*in_place)) : std::nullopt;
            if (!in_place) {
                error(id, "E0203", "compound assignment requires numeric storage");
            } else if (operator_available(*in_place, lhs)) {
                resolve_operator(id, *in_place, lhs, syntax.lhs());
            } else if (operator_available(*plain, lhs) || constant_context_ || query_context_) {
                resolve_operator(id, *plain, lhs, syntax.lhs());
            } else if (!silence(incomplete(lhs))) {
                operator_conformance_error(id, *plain, lhs, syntax.lhs());
            }
        } else if (scaled) {
            auto in_place = *scalar_form(*compound);
            auto plain = plain_form(in_place);
            if (scalar == rhs && operator_available(in_place, lhs)) {
                resolve_operator(id, in_place, lhs, syntax.lhs());
            } else if (scalar == rhs && operator_available(plain, lhs)) {
                resolve_operator(id, plain, lhs, syntax.lhs());
            } else if (!silence(incomplete(lhs))) {
                scalar_operator_error(id, *compound, lhs, rhs);
            }
        }
        if (syntax.op == TokenKind::RemAssign && lhs && !lanewise && !sem_.types.integer(lhs) &&
            !numeric_family(lhs).integral()) {
            error(id, "E0203", "remainder assignment requires integer storage");
        }
        bool integral_only =
            syntax.op != TokenKind::Equal && !compound && syntax.op != TokenKind::RemAssign;
        if (integral_only && lhs && !lanewise && !user_operator && !sem_.types.integer(lhs) &&
            !numeric_family(lhs).integral()) {
            error(id, "E0203",
                  "'" + std::string(spelling(syntax.op)) + "' requires integer storage");
        }
        break;
    }
    case NodeKind::ExpressionStatement:
        if (info(id).resolution == sem::Resolution::ImplicitReturn) {
            const auto& current = sem_.functions[function_.value];
            bool inferring = infers_result() && !infers_wrapper_result();
            auto result = current.coroutine() ? current.output : current.result;
            bool unit = unit_closure(current);
            auto actual = expression(syntax.operand(), unit ? sem::TypeId{} : result);
            if (inferring && actual && actual != builtin(mir::Builtin::Void) &&
                !info(syntax.operand()).no_completion) {
                sem_.functions[function_.value].result = actual;
                require_owned(syntax.operand());
                return true;
            }
            if (inferring && !actual) {
                unknown_results_.insert(function_.value);
                return true;
            }
            if (inferring) {
                unit = true;
                result = sem_.types.tuple({});
            }
            bool diverging = info(syntax.operand()).no_completion;
            if (diverging || (unit && actual != result)) {
                info(id).resolution = sem::Resolution::None;
                if (diverging) {
                    return true;
                }
                require_owned(syntax.operand());
                if (!(syntax.marks & Discarded)) {
                    unused_result(id);
                }
                break;
            }
            require_owned(syntax.operand());
            value_mismatch(syntax.operand(), result, actual);
            return true;
        }
        expression(syntax.operand());
        require_owned(syntax.operand());
        if (info(syntax.operand()).no_completion) {
            return true;
        }
        if (!(syntax.marks & Discarded)) {
            unused_result(id);
        }
        break;
    case NodeKind::Yield: {
        const auto& current = sem_.functions[function_.value];
        if (!current.yields()) {
            std::vector<Label> labels;
            if (current.closure) {
                labels.push_back({node(current.syntax).span, "closures cannot yield"});
            }
            c_.diagnostics.emit({Severity::Error,
                                 "E0230",
                                 "'yield' requires an enclosing generator",
                                 syntax.span,
                                 std::move(labels),
                                 {"declare the result as '-> yields T', or add 'uses Yield<T>' "
                                  "to a helper that also returns a value"},
                                 {}});
            expression(syntax.operand());
            return false;
        }
        if (!defer_loop_depths_.empty()) {
            error(id, "E0284", "a deferred block cannot suspend with yield");
        }
        auto actual = expression(syntax.operand(), current.element);
        require_owned(syntax.operand());
        mismatch(syntax.operand(), current.element, actual);
        return false;
    }
    case NodeKind::Return: {
        if (syntax.modifiers & Become) {
            if (sem_.functions[function_.value].opaque_result) {
                error(id, "E0310", "use an ordinary return for an opaque result");
                return true;
            }
            return check_become(id);
        }
        if (!defer_loop_depths_.empty()) {
            error(id, "E0284", "return cannot escape a deferred block");
        }
        const auto& current = sem_.functions[function_.value];
        if (current.opaque_result) {
            opaque_return(id);
            return true;
        }
        auto expected = current.coroutine() ? current.output : current.result;
        if (infers_result() && !infers_wrapper_result()) {
            auto actual = syntax.operand() ? expression(syntax.operand()) : sem_.types.tuple({});
            require_owned(syntax.operand());
            if (syntax.operand() && info(syntax.operand()).no_completion) {
                return true; // Terminating returns provide no inference evidence.
            }
            if (!actual) {
                unknown_results_.insert(function_.value);
            }
            sem_.functions[function_.value].result = actual;
            return true;
        }
        if (!syntax.operand() && unit_closure(current)) {
            return true;
        }
        auto actual = expression(syntax.operand(), expected);
        require_owned(syntax.operand());
        mismatch(syntax.operand() ? syntax.operand() : id, expected, actual);
        return true;
    }
    case NodeKind::Block:
        return block(id);
    case NodeKind::Switch:
        return check_switch(id);
    case NodeKind::Select:
        return check_select(id);
    case NodeKind::If: {
        // Condition bindings are visible in the then-branch only.
        scopes_.emplace_back();
        check_conditions(syntax.condition());
        bool first = block(syntax.body());
        scopes_.pop_back();
        bool second = syntax.else_body() && (node(syntax.else_body()).kind == NodeKind::Block
                                                 ? block(syntax.else_body())
                                                 : check_statement(syntax.else_body()));
        return first && second;
    }
    case NodeKind::Guard: {
        // The else block cannot see the bindings, which stay visible after the guard.
        block(syntax.else_body());
        if (!diverges(syntax.else_body())) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0224",
                                 "the 'else' block of 'guard' must not fall through",
                                 node(syntax.else_body()).span,
                                 {},
                                 {"end it with 'return', 'break', 'continue' or a trap"},
                                 {}});
        }
        check_conditions(syntax.condition(), true);
        return false;
    }
    case NodeKind::While:
        scopes_.emplace_back();
        check_conditions(syntax.condition());
        enter_loop(id);
        block(syntax.body());
        info(id).endless_loop = node(syntax.condition()).kind == NodeKind::Boolean &&
                                info(syntax.condition()).integer && !loops_.back().breaks;
        exit_loop();
        scopes_.pop_back();
        return info(id).endless_loop || diverges(syntax.condition());
    case NodeKind::For: {
        auto range = node(syntax.condition());
        if ((syntax.modifiers & Async) || range.kind != NodeKind::Binary ||
            (range.op != TokenKind::RangeOpen && range.op != TokenKind::RangeClosed)) {
            return check_iteration(id);
        }
        if (syntax.loop_pattern() && node(syntax.loop_pattern()).kind != NodeKind::PatternBinding) {
            error(syntax.loop_pattern(), "E0223",
                  "an integer range requires a single loop binding");
            return false;
        }
        auto lower = range_bounds(syntax.condition());
        scopes_.emplace_back();
        info(id).type = lower;
        info(id).target = add_local(id, syntax.name, lower, syntax.marks & Mutable);
        if (syntax.loop_pattern()) {
            info(syntax.loop_pattern()) = info(id);
            sem_.functions[function_.value].bindings[syntax.loop_pattern().value] = info(id).target;
            sem_.functions[function_.value].locals[info(id).target].group =
                syntax.loop_pattern().value;
        }
        enter_loop(id);
        block(syntax.body());
        exit_loop();
        scopes_.pop_back();
        break;
    }
    case NodeKind::Break:
    case NodeKind::Continue: {
        auto depth = loops_.size();
        if (syntax.name && !loops_.empty()) {
            auto found = std::find_if(loops_.rbegin(), loops_.rend(),
                                      [&](const LoopFrame& f) { return f.label == syntax.name; });
            if (found == loops_.rend()) {
                std::vector<std::string> visible;
                for (const auto& frame : loops_) {
                    if (frame.label) {
                        visible.push_back("'" + name(frame.label) + "'");
                    }
                }
                std::string note = visible.empty() ? "no enclosing loop has a label; write "
                                                     "'name: while' or 'name: for' to add one"
                                                   : "enclosing loop labels: ";
                for (size_t i = 0; i < visible.size(); ++i) {
                    note += (i ? ", " : "") + visible[i];
                }
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0234",
                     "unknown loop label '" + name(syntax.name) + "'",
                     {syntax.span.file, syntax.name_offset,
                      syntax.name_offset + static_cast<uint32_t>(name(syntax.name).size())},
                     {},
                     {note},
                     {}});
                return false;
            }
            depth = static_cast<size_t>(loops_.rend() - found);
        }
        if (!defer_loop_depths_.empty() && depth <= defer_loop_depths_.back()) {
            error(id, "E0284", "loop control cannot escape a deferred block");
        }
        if (loops_.empty()) {
            error(id, "E0209", "this statement requires an enclosing loop");
            return false;
        }
        loops_[depth - 1].used |= bool(syntax.name);
        loops_[depth - 1].breaks |= syntax.kind == NodeKind::Break;
        info(id).target = loops_[depth - 1].loop.value;
        return false;
    }
    case NodeKind::Defer:
        defer_loop_depths_.push_back(static_cast<unsigned>(loops_.size()));
        block(syntax.body());
        defer_loop_depths_.pop_back();
        break;
    case NodeKind::Unsafe:
        if (sem_.functions[function_.value].const_function) {
            error(id, "E0351", "unsafe operations are unavailable in a pure const function");
        }
        ++unsafe_depth_;
        {
            bool result = block(syntax.body());
            --unsafe_depth_;
            return result;
        }
    case NodeKind::Provide: {
        // A provided local region ends before a tail transfer; borrow validation must reject
        // arguments that still depend on it.
        auto bindings = c_.ast.children(id);
        bool region_only =
            !bindings.empty() && std::all_of(bindings.begin(), bindings.end(), [&](NodeId b) {
                return node(b).annotation() && region_entry(node(b).annotation());
            });
        provide_depth_ += region_only ? 0 : 1;
        bool result = provide_statement(id);
        provide_depth_ -= region_only ? 0 : 1;
        return result;
    }
    case NodeKind::ExtentBlock:
        return extent_statement(id);
    case NodeKind::Scratch:
        return scratch_statement(id);
    default:
        error(id, "E0102", "statement is not implemented in this compiler stage");
        break;
    }
    return false;
}
void Collector::warn(Diagnostic diagnostic) {
    if (body_depth_ && c_.diagnostics.warning_enabled(diagnostic.code)) {
        body_warnings_.push_back(std::move(diagnostic));
    }
}
bool Collector::marked_must_use(NodeId declaration) const {
    if (!declaration) {
        return false;
    }
    for (auto attribute : c_.ast.children(node(declaration).attributes)) {
        if (name(node(attribute).name) == "must_use") {
            return true;
        }
    }
    return false;
}
void Collector::unused_result(NodeId statement) {
    auto operand = node(statement).operand();
    auto type = info(operand).type;
    if (!type || !body_depth_ || !c_.diagnostics.warning_enabled("W0001")) {
        return;
    }
    auto& types = sem_.types;
    auto definition = types[type].definition ? types[type].definition : type;
    const auto& current = sem_.functions[function_.value];
    Diagnostic diagnostic{Severity::Warning, "W0001", {}, node(operand).span, {}, {}, {}};
    bool future = false;
    auto called = [&]() -> const sem::Function* {
        if (node(operand).kind == NodeKind::Call &&
            (info(operand).resolution == sem::Resolution::Function ||
             info(operand).resolution == sem::Resolution::Primitive) &&
            info(operand).target < sem_.functions.size()) {
            return &sem_.functions[info(operand).target];
        }
        return nullptr;
    }();
    if (types[type].kind == sem::TypeKind::Enum &&
        types.enumeration(type).family == mir::EnumFamily::Result) {
        diagnostic.message = "unused Result; the error it may hold is ignored";
        diagnostic.notes = {"handle it with 'switch', propagate the error with '?', or discard "
                            "it on purpose with '_ = ...'"};
    } else if (types[type].kind == sem::TypeKind::Record && types.record(definition).coroutine) {
        const auto& coroutine = sem_.functions[types.record(definition).coroutine.value];
        if (coroutine.generator) {
            diagnostic.message = "unused generator; calling a generator creates a lazy "
                                 "iterator, and its body does not run until it is iterated";
            diagnostic.notes = {"iterate it with 'for value in consume ...', or discard it on "
                                "purpose with '_ = ...'"};
        } else if (coroutine.requesting) {
            diagnostic.message = "unused frame; calling a function that uses a suspending effect "
                                 "runs none of its body until it is awaited";
            diagnostic.notes = {"'await' it, or discard it on purpose with '_ = ...'"};
        } else if (coroutine.yielding) {
            diagnostic.message = "unused frame; calling a function that uses Yield<T> runs none "
                                 "of its body until a generator awaits it";
            diagnostic.notes = {"'await' it from a generator or a function that yields the same "
                                "element, or discard it on purpose with '_ = ...'"};
        } else {
            future = true;
            diagnostic.message = "unused future; calling an async function creates a lazy "
                                 "future, and its body does not run until it is awaited";
            diagnostic.notes = {"dropping a future cancels it: 'await' it, run it on an "
                                "executor, or discard it on purpose with '_ = ...'"};
        }
    } else if (sem_.future_protocol && types.conforms(type, sem_.future_protocol)) {
        future = true;
        diagnostic.message = "unused future; futures are lazy and do nothing until awaited";
        diagnostic.notes = {"dropping a future cancels it: 'await' it, run it on an executor, "
                            "or discard it on purpose with '_ = ...'"};
    } else if (called && called->must_use) {
        diagnostic.message = "unused result of '" + name(called->name) +
                             "', which is marked "
                             "@must_use";
        diagnostic.labels.push_back({called->span, "declared @must_use here"});
        diagnostic.notes = {"use the result, or discard it on purpose with '_ = ...'"};
    } else if ((types[type].kind == sem::TypeKind::Record ||
                types[type].kind == sem::TypeKind::Enum) &&
               marked_must_use(types[definition].declaration)) {
        diagnostic.message =
            "unused value of type '" + type_name(type) + "', which is marked @must_use";
        diagnostic.labels.push_back(
            {node(types[definition].declaration).span, "declared @must_use here"});
        diagnostic.notes = {"use the value, or discard it on purpose with '_ = ...'"};
    } else {
        return;
    }
    auto begin = SourceSpan{diagnostic.span.file, diagnostic.span.begin, diagnostic.span.begin};
    uint8_t group = 0;
    if (future && current.async) {
        diagnostic.fixes.push_back({begin, "await ", false, group++});
    }
    auto enclosing = current.coroutine() ? current.output : current.result;
    if (!future && types.valid(enclosing) && types[enclosing].kind == sem::TypeKind::Enum &&
        types.enumeration(enclosing).family == mir::EnumFamily::Result &&
        types[type].kind == sem::TypeKind::Enum &&
        types.enumeration(type).family == mir::EnumFamily::Result) {
        auto end = SourceSpan{diagnostic.span.file, diagnostic.span.end, diagnostic.span.end};
        diagnostic.fixes.push_back({end, "?", false, group++});
    }
    diagnostic.fixes.push_back({begin, "_ = ", false, group});
    warn(std::move(diagnostic));
}
void Collector::unreachable(NodeId diverging, NodeId first, NodeId last) {
    auto span = joined(node(first).span, node(last).span);
    const char* reason = "this statement never completes normally";
    switch (node(diverging).kind) {
    case NodeKind::Return:
        reason = "the function returns here";
        break;
    case NodeKind::Break:
        reason = "the loop exits here";
        break;
    case NodeKind::Continue:
        reason = "the loop continues with its next iteration here";
        break;
    default:
        break;
    }
    warn({Severity::Warning,
          "W0003",
          "unreachable code",
          span,
          {{node(diverging).span, reason}},
          {"statements after 'return', 'break', 'continue', a Never call, an endless loop, "
           "or a branch where every path terminates, never run"},
          {}});
}
void Collector::unused_locals(sem::FunctionId id) {
    const auto& function = sem_.functions[id.value];
    auto exempt = [&](Atom atom) {
        auto spelling = c_.atoms.get(atom);
        // An extent's view of a field path (`view.x`) is not a name the user can rename.
        return spelling.empty() || spelling[0] == '_' || spelling[0] == '$' ||
               spelling.find('.') != std::string_view::npos;
    };
    auto name_span = [&](NodeId syntax, SourceSpan span, Atom atom) {
        if (auto offset = node(syntax).name_offset) {
            span = {span.file, offset, offset + static_cast<uint32_t>(c_.atoms.get(atom).size())};
        }
        return span;
    };
    auto capture_local = [&](uint32_t index) {
        return std::find(function.capture_locals.begin(), function.capture_locals.end(), index) !=
               function.capture_locals.end();
    };
    // Deterministic order (bindings is a hash map); alternatives of one arm share a local
    // and report it at its first binding.
    std::vector<std::pair<NodeId, uint32_t>> bindings;
    for (auto [syntax, index] : function.bindings) {
        const auto& local = function.locals[index];
        if (!local.parameter && !exempt(local.name) && !capture_local(index)) {
            bindings.push_back({NodeId{syntax}, index});
        }
    }
    std::sort(bindings.begin(), bindings.end(), [&](const auto& a, const auto& b) {
        return a.second != b.second ? a.second < b.second
                                    : node(a.first).span.begin < node(b.first).span.begin;
    });
    bindings.erase(std::unique(bindings.begin(), bindings.end(),
                               [](const auto& a, const auto& b) { return a.second == b.second; }),
                   bindings.end());
    struct Keyword {
        NodeId syntax;
        bool used = false, written = false;
    };
    std::vector<Keyword> keywords;
    for (auto [syntax, index] : bindings) {
        const auto& local = function.locals[index];
        if (!local.used) {
            auto spelling = std::string(c_.atoms.get(local.name));
            auto span = name_span(syntax, local.span, local.name);
            c_.diagnostics.emit({Severity::Warning,
                                 "W0002",
                                 "unused binding '" + spelling + "'",
                                 span,
                                 {},
                                 {"if this is intentional, name it '_" + spelling + "' or '_'"},
                                 {{span, "_" + spelling, false, 0}}});
        }
        if (!local.mutable_local) {
            continue;
        }
        NodeId owner = local.group ? NodeId{local.group} : syntax;
        auto found = std::find_if(keywords.begin(), keywords.end(),
                                  [&](const Keyword& k) { return k.syntax == owner; });
        if (found == keywords.end()) {
            keywords.push_back({owner});
            found = keywords.end() - 1;
        }
        found->used |= local.used;
        found->written |= local.written;
    }
    for (const auto& keyword : keywords) {
        auto span = node(keyword.syntax).span;
        span.end = span.begin + 3;
        if (!keyword.used || keyword.written || c_.sources.text(span) != "var") {
            continue;
        }
        c_.diagnostics.emit({Severity::Warning,
                             "W0005",
                             "this 'var' is never mutated",
                             span,
                             {},
                             {"declare it with 'let'; it is never assigned, passed inout, "
                              "mutably borrowed or used as a mutating receiver"},
                             {{span, "let", false, 0}}});
    }
    if (!function.closure && !function.inline_handler) {
        return;
    }
    std::vector<bool> used_by_handler;
    if (function.inline_handler) {
        if (!handler_captures_complete(function)) {
            return;
        }
        for (auto operation : handler_operations_.at(function.inline_handler.value)) {
            const auto& used = sem_.functions[operation.value].captures_used;
            used_by_handler.resize(std::max(used_by_handler.size(), used.size()));
            for (size_t i = 0; i < used.size(); ++i) {
                used_by_handler[i] = used_by_handler[i] || used[i];
            }
        }
    }
    auto literal = function.inline_handler ? function.inline_handler : function.syntax;
    auto captures = c_.ast.children(node(literal).captures());
    bool consuming = function.closure_mode() == cfg::CallMode::Consuming;
    for (uint32_t i = 0; i < captures.size(); ++i) {
        auto capture = captures[i];
        bool used = function.inline_handler ? i < used_by_handler.size() && used_by_handler[i]
                    : consuming ? i < function.capture_locals.size() &&
                                      function.locals[function.capture_locals[i]].used
                                : i < function.captures_used.size() && function.captures_used[i];
        if (used || exempt(node(capture).name)) {
            continue;
        }
        if (sem_.evidence.contains(capture.value)) {
            auto effect = node(capture).annotation() ? node(node(capture).annotation()).name
                                                     : node(capture).name;
            c_.diagnostics.emit({Severity::Warning,
                                 "W0002",
                                 "unused effect capture '" + name(effect) + "'",
                                 node(capture).span,
                                 {},
                                 {"remove the capture"},
                                 {}});
            continue;
        }
        auto spelling = std::string(c_.atoms.get(node(capture).name));
        if (node(capture).op == TokenKind::Identifier) {
            // A shorthand `[n]` cannot become `_n`: that would capture another binding.
            c_.diagnostics.emit({Severity::Warning,
                                 "W0002",
                                 "unused capture '" + spelling + "'",
                                 node(capture).span,
                                 {},
                                 {"remove the capture"},
                                 {}});
            continue;
        }
        auto span = name_span(capture, node(capture).span, node(capture).name);
        c_.diagnostics.emit(
            {Severity::Warning,
             "W0002",
             "unused capture '" + spelling + "'",
             span,
             {},
             {"remove the capture, or name it '_" + spelling + "' if it only keeps a value alive"},
             {{span, "_" + spelling, false, 0}}});
    }
}
bool Collector::repeated_lane(NodeId swizzle) const {
    const auto& lanes = sem_.info.at(swizzle.value);
    uint32_t seen = 0;
    for (uint64_t i = 0; i < lanes.integer; ++i) {
        auto lane = 1u << ((lanes.target >> (2 * i)) & 3);
        if (seen & lane) {
            return true;
        }
        seen |= lane;
    }
    return false;
}
void Collector::mark_written(NodeId place) {
    while (place) {
        const auto& syntax = node(place);
        auto resolution = info(place).resolution;
        if (syntax.kind == NodeKind::Name && resolution == sem::Resolution::ColumnRow) {
            place = column_row_node(place);
            continue;
        }
        if (resolution == sem::Resolution::ColumnField) {
            info(place).integer = 1;
        }
        if (syntax.kind == NodeKind::Name) {
            if (resolution == sem::Resolution::Local) {
                sem_.functions[function_.value].locals[info(place).target].written = true;
            }
            return;
        }
        if (syntax.kind == NodeKind::Index && resolution == sem::Resolution::Subscript) {
            mutable_subscript(place);
        }
        bool inherits =
            ((syntax.kind == NodeKind::Member || syntax.kind == NodeKind::Unary) &&
             (resolution == sem::Resolution::Field || resolution == sem::Resolution::OwnerPayload ||
              resolution == sem::Resolution::Lane || resolution == sem::Resolution::Swizzle ||
              resolution == sem::Resolution::ColumnField)) ||
            (syntax.kind == NodeKind::Index &&
             (resolution == sem::Resolution::Lane || resolution == sem::Resolution::ColumnRow)) ||
            (syntax.kind == NodeKind::Index && (resolution == sem::Resolution::Subscript ||
                                                resolution == sem::Resolution::SubscriptSet)) ||
            (syntax.kind == NodeKind::Index && syntax.base() && info(syntax.base()).type &&
             sem_.types[info(syntax.base()).type].kind == sem::TypeKind::Array);
        if (!inherits) {
            return;
        }
        place = syntax.base();
    }
}
SourceSpan Collector::label_span(NodeId loop) const {
    auto span = node(loop).span;
    return {span.file, span.begin,
            span.begin + static_cast<uint32_t>(c_.atoms.get(node(loop).label).size())};
}
void Collector::enter_loop(NodeId loop) {
    if (auto label = node(loop).label) {
        for (const auto& frame : loops_) {
            if (frame.label == label) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0235",
                                     "label '" + name(label) + "' shadows an enclosing loop label",
                                     label_span(loop),
                                     {{label_span(frame.loop), "the enclosing label is here"}},
                                     {"choose a different name for the inner loop"},
                                     {}});
                break;
            }
        }
    }
    loops_.push_back({node(loop).label, loop});
}
void Collector::exit_loop() {
    auto frame = loops_.back();
    loops_.pop_back();
    if (!frame.label || frame.used) {
        return;
    }
    auto span = label_span(frame.loop);
    const auto& text = c_.sources.file(span.file).text;
    auto end = span.end;
    while (end < text.size() && (text[end] == ' ' || text[end] == '\t')) {
        ++end;
    }
    if (end < text.size() && text[end] == ':') {
        ++end;
        while (end < text.size() && (text[end] == ' ' || text[end] == '\t')) {
            ++end;
        }
    }
    warn({Severity::Warning,
          "W0004",
          "unused loop label '" + name(frame.label) + "'",
          span,
          {},
          {"no 'break' or 'continue' names this label"},
          {{{span.file, span.begin, end}, "", false, 0}}});
}
} // namespace yugo::detail
