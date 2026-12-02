#include "collect.h"

namespace yugo::detail {
bool Collector::span_iteration(sem::TypeId type, bool writable) const {
    auto contiguous = sem_.types.contiguous_iterable_protocol;
    if (!contiguous || !sem_.types.conforms(type, contiguous)) {
        return false;
    }
    if (!writable) {
        return true;
    }
    auto mutable_span = protocol_names_.find("core.MutableContiguousCollection");
    return mutable_span != protocol_names_.end() && sem_.types.conforms(type, mutable_span->second);
}
bool Collector::steps_iteration(sem::TypeId iterator) const {
    auto step = sem_.iterator_step_requirement;
    if (!step || !iterator) {
        return false;
    }
    const auto kind = sem_.types[iterator].kind;
    if (kind == sem::TypeKind::Parameter || kind == sem::TypeKind::Dynamic) {
        return true;
    }
    auto witness = sem_.witness(iterator, step);
    return witness && witness != sem_.functions[step.value].default_implementation;
}
// The hidden binding owns the source or loan for the whole loop. Expand into
// checked syntax so ordinary cleanup handles every exit.
bool Collector::check_iteration(NodeId id) {
    const auto syntax = node(id);
    const auto mode = node(syntax.condition());
    const bool explicit_mode = mode.kind == NodeKind::Unary &&
                               (mode.op == TokenKind::Borrow || mode.op == TokenKind::Inout ||
                                mode.op == TokenKind::Consume);
    bool copying = !explicit_mode;
    const auto operation = explicit_mode ? mode.op : TokenKind::Borrow;
    const auto operand = explicit_mode ? mode.operand() : syntax.condition();
    if (iteration_nodes_ > 65536 - 96) {
        error(id, "E0252", "collection iteration expansion exceeds the compilation limit");
        return false;
    }
    bool sliced = node(operand).kind == NodeKind::Index && slice_index(operand);
    auto source = sliced && operation == TokenKind::Inout ? expression(syntax.condition())
                                                          : expression(operand);
    if (!source) {
        return false;
    }
    if (!explicit_mode && !(syntax.modifiers & Async) && extent_indices(operand, source)) {
        return check_extent_iteration(id, operand);
    }
    const bool awaited = syntax.modifiers & Async;
    if (awaited && (!await_allowed(id) || !async_iterator_contract(id))) {
        return false;
    }
    bool closed_range = false;
    if (!awaited && (!explicit_mode || operation == TokenKind::Consume) &&
        range_type(source, &closed_range)) {
        return check_range_iteration(id, syntax.condition(), closed_range);
    }
    if (sem_.functions[function_.value].const_function) {
        error(id, "E0351", "collection iteration is unavailable in a pure const function");
        return false;
    }
    bool consume = operation == TokenKind::Consume;
    bool writable = operation == TokenKind::Inout;
    auto kind = sem_.types[source].kind;
    bool array = kind == sem::TypeKind::Array;
    bool span = kind == sem::TypeKind::Span;
    const bool columns = bool(column_element(source));
    if (columns && consume) {
        error(syntax.condition(), "E0258",
              "core.FixedColumns supports copied, borrowed or mutable iteration only");
        return false;
    }
    if (columns && !copying && syntax.loop_pattern() &&
        node(syntax.loop_pattern()).kind != NodeKind::PatternBinding) {
        error(syntax.loop_pattern(), "E0362",
              "a borrowed or mutable loop over core.FixedColumns binds one name to each row");
        return false;
    }
    if (span && consume) {
        error(syntax.condition(), "E0258",
              "a span supports copied, borrowed or mutable iteration only");
        return false;
    }
    // A borrowed computed source lives in a hidden temporary for the whole loop.
    if (writable && !info(operand).place && !sliced && !span) {
        error(operand, "E0216", "mutable iteration requires named mutable storage");
        return false;
    }
    bool iterator = false;
    bool implicit_owned = false;
    auto generator = frame_function(source);
    const bool generated = generator && sem_.functions[generator.value].generator;
    const bool async_generated = generated && sem_.functions[generator.value].async;
    const bool requesting =
        generated && !async_generated && sem_.functions[generator.value].requesting;
    const bool owned_source = consume || (!explicit_mode && !info(operand).place);
    if (awaited) {
        bool conforms =
            async_generated || sem_.types.conforms(source, sem_.async_iterator_protocol);
        std::vector<std::string> notes;
        if (!conforms &&
            (generated || (protocol_names_.contains("core.Iterator") &&
                           sem_.types.conforms(source, protocol_names_.at("core.Iterator"))))) {
            notes.push_back("iterate a synchronous sequence with 'for x in'");
        } else if (conforms && !owned_source) {
            notes.push_back(explicit_mode ? "an asynchronous sequence is iterated by consuming "
                                            "it: 'for await x in consume'"
                                          : "an asynchronous sequence requires explicit 'consume'");
        }
        if (!conforms || !owned_source) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0258",
                                 conforms ? "'for await' consumes the sequence it steps through"
                                          : "'for await' requires conformance to "
                                            "'core.AsyncIterator'",
                                 node(syntax.condition()).span,
                                 {},
                                 std::move(notes),
                                 {}});
            return false;
        }
        consume = true;
        copying = false;
        iterator = true;
        implicit_owned = !explicit_mode;
    } else if (async_generated) {
        auto at = node(syntax.loop_pattern() ? syntax.loop_pattern() : syntax.condition()).span;
        c_.diagnostics.emit({Severity::Error,
                             "E0258",
                             "an async generator is iterated with 'for await'",
                             node(syntax.condition()).span,
                             {},
                             {"its elements arrive later, so the loop waits for each one"},
                             {{{at.file, at.begin, at.begin}, "await ", true}}});
        return false;
    } else if (requesting && owned_source) {
        consume = true;
        copying = false;
        iterator = true;
        implicit_owned = !explicit_mode;
    } else if (!array && !span && !columns) {
        auto contract = consume    ? "core.ConsumingIterable"
                        : writable ? "core.MutableIterable"
                                   : "core.Iterable";
        auto protocol = protocol_names_.find(contract);
        bool conforms =
            protocol != protocol_names_.end() && sem_.types.conforms(source, protocol->second);
        if (!conforms && !explicit_mode) {
            auto direct = protocol_names_.find("core.Iterator");
            auto owning = protocol_names_.find("core.ConsumingIterable");
            iterator =
                direct != protocol_names_.end() && sem_.types.conforms(source, direct->second);
            const bool copyable = sem_.types.copyable(source);
            bool copied_source = copyable && owning != protocol_names_.end() &&
                                 sem_.types.conforms(source, owning->second);
            if ((iterator && (!info(operand).place || copyable)) || copied_source) {
                consume = true;
                copying = false;
                implicit_owned = true;
                conforms = copied_source;
            } else {
                iterator = false;
            }
        }
        if (!conforms && consume) {
            auto direct = protocol_names_.find("core.Iterator");
            iterator =
                direct != protocol_names_.end() && sem_.types.conforms(source, direct->second);
        }
        if (!conforms && !iterator) {
            std::vector<std::string> notes;
            if (copying) {
                notes.push_back("an owning iterator or generator requires explicit 'consume'");
            } else if (requesting) {
                notes.push_back("a generator that uses a suspending effect is iterated by "
                                "consuming it: 'for x in consume'");
            }
            if (sem_.types.scoped(source)) {
                notes.push_back("a container of views does not conform to the collection "
                                "protocols; iterate its span() instead");
            }
            c_.diagnostics.emit({Severity::Error,
                                 "E0258",
                                 consume ? "consuming iteration requires conformance to "
                                           "'core.ConsumingIterable' or 'core.Iterator'"
                                         : "this iteration mode requires conformance to '" +
                                               std::string(contract) + "'",
                                 node(syntax.condition()).span,
                                 {},
                                 std::move(notes),
                                 {}});
            return false;
        }
    }
    const auto prefix = "$iteration_" + std::to_string(id.value) + "_";
    auto add = [&](Node n) {
        ++iteration_nodes_;
        auto result = c_.ast.add(std::move(n));
        sem_.info.resize(c_.ast.size());
        return result;
    };
    auto named = [&](NodeKind kind, std::string_view name) {
        Node n{kind, mode.span};
        n.name = c_.atoms.intern(name);
        return add(std::move(n));
    };
    auto reference = [&](std::string_view suffix) {
        return named(NodeKind::Name, prefix + std::string(suffix));
    };
    auto member = [&](NodeId base, std::string_view name) {
        Node n{NodeKind::Member, mode.span};
        n.name = c_.atoms.intern(name);
        n.set_base(base);
        return add(std::move(n));
    };
    auto unary = [&](TokenKind op, NodeId operand) {
        Node n{NodeKind::Unary, mode.span};
        n.op = op;
        n.set_operand(operand);
        return add(std::move(n));
    };
    auto binding = [&](Atom name, NodeId value, bool mutable_value) {
        Node n{NodeKind::Binding, mode.span};
        n.name = name;
        n.marks = mutable_value ? Mutable : NodeMark{};
        n.set_initializer(value);
        return add(std::move(n));
    };
    auto block_node = [&](std::vector<NodeId> children) {
        Node n{NodeKind::Block, mode.span};
        n.children = c_.ast.list(children);
        return add(std::move(n));
    };
    auto call = [&](NodeId callee, std::vector<NodeId> values) {
        std::vector<NodeId> arguments;
        for (auto value : values) {
            Node arg{NodeKind::Argument, mode.span};
            arg.set_operand(value);
            arguments.push_back(add(std::move(arg)));
        }
        Node n{NodeKind::Call, mode.span};
        n.set_callee(callee);
        n.children = c_.ast.list(arguments);
        return add(std::move(n));
    };
    auto integer = [&](uint64_t value, sem::ParameterId parameter = {}) {
        auto result = named(NodeKind::Integer, "");
        info(result).type = sem::builtin(mir::Builtin::I64);
        info(result).constant = !parameter;
        info(result).integer = value;
        if (parameter) {
            info(result).resolution = sem::Resolution::SizeParameter;
            info(result).target = parameter.value;
        }
        inferred_inputs_.insert(result.value);
        return result;
    };
    NodeId user_binding;
    auto user_body = [&](NodeId value) {
        if (copying) {
            iteration_copies_.insert(value.value);
        }
        if (!syntax.loop_pattern() ||
            node(syntax.loop_pattern()).kind == NodeKind::PatternBinding) {
            user_binding = binding(syntax.name, value, syntax.marks & Mutable);
            auto& declared = c_.ast[user_binding];
            declared.span = syntax.loop_pattern() ? node(syntax.loop_pattern()).span : syntax.span;
            declared.name_offset = syntax.name_offset;
            return block_node({user_binding, syntax.body()});
        }
        // Owned copies must first pass ordinary mandatory copy checking; matching a
        // borrowed noncopyable value would otherwise silently bind references.
        std::vector<NodeId> body;
        if (copying) {
            body.push_back(binding(c_.atoms.intern(prefix + "value"), value, false));
            value = unary(TokenKind::Consume, reference("value"));
        }
        Node arm{NodeKind::SwitchArm, node(syntax.loop_pattern()).span};
        arm.children = c_.ast.list({syntax.loop_pattern()});
        arm.set_body(syntax.body());
        Node selection{NodeKind::Switch, arm.span};
        selection.op = TokenKind::For;
        selection.set_operand(value);
        selection.children = c_.ast.list({add(std::move(arm))});
        body.push_back(add(std::move(selection)));
        return block_node(std::move(body));
    };
    std::vector<NodeId> statements;
    NodeId initializer = implicit_owned ? operand
                         : copying      ? unary(TokenKind::Borrow, operand)
                                        : syntax.condition();
    if (consume) {
        // Fresh rvalues already transfer ownership; consume names explicitly.
        if (!info(operand).place) {
            initializer = operand;
        }
        if (!iterator) {
            auto helper = sem_.names.find(array ? "core.array_into_iter" : "core.into_iter");
            if (helper == sem_.names.end()) {
                error(id, "E0258", "consuming iteration requires the core iteration module");
                return false;
            }
            initializer = call(named(NodeKind::Name, "$into_iter"), {initializer});
            iteration_callees_[initializer.value] = helper->second;
        }
    } else if (span && (sliced || !info(operand).place)) {
        initializer = sliced && writable ? syntax.condition() : operand;
    } else if (span) {
        initializer = unary(operation, operand);
        sem_.iteration_reborrows.insert(initializer.value);
    }
    statements.push_back(binding(c_.atoms.intern(prefix + "source"), initializer, consume));
    // `$view` is the collection's span for the whole loop; the source keeps it borrowed.
    const bool viewed = !consume && !array && !span && span_iteration(source, writable);
    if (viewed) {
        auto method =
            member(member(reference("source"), "pointee"), writable ? "mutable_span" : "span");
        statements.push_back(binding(c_.atoms.intern(prefix + "view"), call(method, {}), false));
    }
    // The synthesized loop is the one `break` and `continue` exit: it carries the label,
    // and the user loop's span, which starts at that label.
    auto labelled = [&](Node& loop) {
        if (syntax.label) {
            loop.label = syntax.label;
            loop.span = syntax.span;
        }
    };
    if (!consume && (array || span || viewed || columns)) {
        const auto elements = viewed ? "view" : "source";
        // A growable core.Columns counts its rows once, at the start (the loop holds it).
        const bool growable = columns && sem_.types.record(source).growable_columns();
        NodeId column_view;
        if (growable && !copying) {
            // Read count before the view takes its reborrow. The source binding still
            // holds the owner for the whole loop, including every early exit.
            auto count_call = call(member(member(reference("source"), "pointee"), "count"), {});
            statements.push_back(binding(c_.atoms.intern(prefix + "count"), count_call, false));
            auto method = member(member(reference("source"), "pointee"),
                                 writable ? "mutable_columns" : "columns");
            column_view = binding(c_.atoms.intern(prefix + "columns"), call(method, {}), false);
            statements.push_back(column_view);
        }
        const auto count = columns && !growable
                               ? sem_.types.array(sem_.types.record(source).fields[0].type).count
                           : array ? sem_.types.array(source).count
                                   : sem::Size{};
        Node range{NodeKind::Binary, mode.span};
        range.op = TokenKind::RangeOpen;
        range.set_lhs(integer(0));
        range.set_rhs(span || viewed ? member(reference(elements), "count")
                      : column_view  ? reference("count")
                      : growable ? call(member(member(reference("source"), "pointee"), "count"), {})
                                 : integer(count.value, count.parameter));
        Node index{NodeKind::Index, mode.span};
        index.set_base(span || viewed ? reference(elements)
                                      : member(reference("source"), "pointee"));
        index.set_rhs(reference("index"));
        Node loop{NodeKind::For, mode.span};
        labelled(loop);
        loop.name = c_.atoms.intern(prefix + "index");
        loop.set_condition(add(std::move(range)));
        auto value = add(std::move(index));
        sem_.in_range_indexes.insert(value.value);
        if (column_view) {
            sem_.column_iteration_views[value.value] = {column_view};
            sem_.column_iteration_bindings[column_view.value] = value;
        }
        if (columns && !copying) {
            auto body = block_node({syntax.body()});
            row_alias_blocks_[body.value] = {syntax.name, value};
            loop.set_body(body);
        } else {
            loop.set_body(user_body(copying ? value : unary(operation, value)));
        }
        statements.push_back(add(std::move(loop)));
    } else {
        auto receiver = [&]() {
            return consume ? reference("source") : member(reference("source"), "pointee");
        };
        if (!consume) {
            statements.push_back(binding(c_.atoms.intern(prefix + "cursor"),
                                         call(member(receiver(), "make_cursor"), {}), true));
        }
        std::vector<NodeId> arguments;
        if (!consume) {
            arguments.push_back(unary(TokenKind::Amp, reference("cursor")));
        }
        sem::TypeId driven;
        if (consume && !requesting && !awaited) {
            driven = iterator ? source
                     : array  ? sem::TypeId{}
                              : sem_.types.projection(source, c_.atoms.intern("OwnedIterator"),
                                                      "OwnedIterator");
        }
        const bool stepped = steps_iteration(driven);
        auto next = NodeId{};
        if (stepped) {
            next = call(member(receiver(), "step"), {});
        } else if (requesting || awaited) {
            Node step{NodeKind::Await, mode.span};
            step.op = TokenKind::For;
            step.set_operand(reference("source"));
            next = add(std::move(step));
        } else {
            next = call(member(receiver(), writable ? "next_mut" : "next"), arguments);
        }
        auto constructor = [&](std::string_view spelling, std::vector<NodeId> payload) {
            Node pattern{NodeKind::PatternConstructor, mode.span};
            pattern.name = c_.atoms.intern(spelling);
            if (!payload.empty()) {
                pattern.marks = Grouped;
                pattern.children = c_.ast.list(payload);
            }
            return add(std::move(pattern));
        };
        auto arm = [&](NodeId pattern, NodeId body) {
            Node result{NodeKind::SwitchArm, mode.span};
            result.children = c_.ast.list({pattern});
            result.set_body(body);
            return add(std::move(result));
        };
        Node payload{NodeKind::PatternBinding, mode.span};
        payload.name = c_.atoms.intern(prefix + "element");
        payload.op = TokenKind::Let;
        auto element = add(std::move(payload));
        auto value = copying ? member(reference("element"), "pointee")
                             : unary(TokenKind::Consume, reference("element"));
        // Keep the step() skip arm empty instead of using continue: both arms must reach
        // one latch for the optimizer to see a single loop.
        std::vector<NodeId> arms{
            arm(constructor("none", {}), block_node({add(Node{NodeKind::Break, mode.span})}))};
        if (stepped) {
            arms.push_back(arm(constructor("some", {constructor("none", {})}), block_node({})));
            arms.push_back(
                arm(constructor("some", {constructor("some", {element})}), user_body(value)));
        } else {
            arms.push_back(arm(constructor("some", {element}), user_body(value)));
        }
        Node selection{NodeKind::Switch, mode.span};
        selection.set_operand(next);
        selection.children = c_.ast.list(arms);
        Node loop{NodeKind::While, mode.span};
        labelled(loop);
        auto truth = named(NodeKind::Boolean, "true");
        c_.ast[truth].op = TokenKind::True;
        loop.set_condition(truth);
        loop.set_body(block_node({add(std::move(selection))}));
        statements.push_back(add(std::move(loop)));
    }
    auto expanded = block_node(std::move(statements));
    sem_.iteration_bodies[id.value] = expanded;
    block(expanded);
    if (user_binding) {
        auto local = info(user_binding).target;
        info(id).type = info(user_binding).type;
        info(id).target = local;
        auto& bindings = sem_.functions[function_.value].bindings;
        bindings[id.value] = local;
        if (syntax.loop_pattern()) {
            info(syntax.loop_pattern()) = info(user_binding);
            bindings[syntax.loop_pattern().value] = local;
        }
    }
    if (syntax.loop_pattern()) {
        std::vector<NodeId> pending{syntax.loop_pattern()};
        while (!pending.empty()) {
            auto part = pending.back();
            pending.pop_back();
            if (node(part).kind == NodeKind::PatternBinding && info(part).target) {
                sem_.functions[function_.value].locals[info(part).target].group =
                    syntax.loop_pattern().value;
            }
            if (node(part).kind == NodeKind::PatternField) {
                pending.push_back(node(part).operand());
            } else {
                for (auto child : c_.ast.children(part)) {
                    pending.push_back(child);
                }
            }
        }
    }
    return false;
}
} // namespace yugo::detail
