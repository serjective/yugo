#include "collect.h"

// Extent brands exist only inside their block and erase before MIR. Checked constructors
// establish equal span counts and bounded indices, independently of borrow validation.
namespace yugo::detail {
void Collector::resolve_extent_definitions() {
    if (!sem_.extent_definition) {
        sem_.extent_definition = sem_.types.named("core.Extent");
        sem_.index_definition = sem_.types.named("core.Index");
    }
}
sem::TypeId Collector::extent_brand(sem::TypeId type) {
    resolve_extent_definitions();
    if (!type || !sem_.extent_definition) {
        return {};
    }
    const auto& data = sem_.types[type];
    if (data.definition != sem_.extent_definition || data.arguments.size() != 1) {
        return {};
    }
    return data.arguments[0].type;
}
sem::TypeId Collector::index_brand(sem::TypeId type) {
    resolve_extent_definitions();
    if (!type || !sem_.index_definition) {
        return {};
    }
    const auto& data = sem_.types[type];
    if (data.definition != sem_.index_definition || data.arguments.size() != 1) {
        return {};
    }
    return data.arguments[0].type;
}
bool Collector::escaped_brand(NodeId id, sem::TypeId type, std::string_view what) {
    if (!type || !sem_.types.has_brands()) {
        return false;
    }
    std::vector<sem::ParameterId> mentioned;
    sem_.types.brands_of(type, mentioned);
    for (auto brand : mentioned) {
        if (std::find(generic_context_.begin(), generic_context_.end(), brand) !=
            generic_context_.end()) {
            continue;
        }
        const auto& parameter = sem_.types.parameter(brand);
        std::vector<Label> labels;
        if (parameter.syntax && node(parameter.syntax).kind == NodeKind::ExtentBlock) {
            const auto& block = node(parameter.syntax);
            labels.push_back({{block.span.file, block.name_offset,
                               block.name_offset + static_cast<uint32_t>(name(block.name).size())},
                              "the extent is declared here; it exists only inside its block"});
        }
        c_.diagnostics.emit(
            {Severity::Error,
             "E0294",
             std::string(what) + " '" + type_name(type) + "' names the extent '" +
                 parameter.display_name + "' outside its block",
             node(id).span,
             std::move(labels),
             {"values of an extent's types are used inside its block; return a plain value "
              "(i.value, or the span without its extent) instead"},
             {}});
        return true;
    }
    return false;
}
bool Collector::extent_statement(NodeId id) {
    const auto syntax = node(id);
    resolve_extent_definitions();
    if (!sem_.extent_definition || !sem_.index_definition) {
        error(id, "E0292", "extent blocks require the core module");
        return false;
    }
    if (sem_.functions[function_.value].const_function || constant_context_) {
        error(id, "E0351", "extent blocks are unavailable in a pure const function");
        return false;
    }
    if (iteration_nodes_ > 65536 - 96) {
        error(id, "E0252", "extent block expansion exceeds the compilation limit");
        return false;
    }
    auto extent_span =
        SourceSpan{syntax.span.file, syntax.name_offset,
                   syntax.name_offset + static_cast<uint32_t>(name(syntax.name).size())};
    if (auto shadowed = generic_parameter(syntax.name)) {
        std::vector<Label> labels;
        if (auto earlier = sem_.types.parameter(shadowed).syntax) {
            labels.push_back(
                {node(earlier).kind == NodeKind::ExtentBlock
                     ? SourceSpan{node(earlier).span.file, node(earlier).name_offset,
                                  node(earlier).name_offset +
                                      static_cast<uint32_t>(name(node(earlier).name).size())}
                     : node(earlier).span,
                 "the earlier one is declared here"});
        }
        c_.diagnostics.emit(
            {Severity::Error,
             "E0292",
             "the extent '" + name(syntax.name) + "' shadows a generic parameter or another extent",
             extent_span,
             std::move(labels),
             {"give the extent its own name"},
             {}});
        return false;
    }
    struct Operand {
        NodeId syntax, name;
        bool writable = false;
        std::string path;
        Atom root;
    };
    std::vector<Operand> operands;
    for (auto child : c_.ast.children(id)) {
        Operand operand{child, child, false, {}, {}};
        if (node(child).kind == NodeKind::Unary && node(child).op == TokenKind::Inout) {
            operand.name = node(child).operand();
            operand.writable = true;
        }
        auto root = operand.name;
        while (root && node(root).kind == NodeKind::Member) {
            root = node(root).base();
        }
        if (!root || node(root).kind != NodeKind::Name) {
            error(child, "E0292", "an extent operand is the name of a span or collection");
            return false;
        }
        operand.root = node(root).name;
        operand.path = path_spelling(operand.name);
        for (const auto& earlier : operands) {
            bool earlier_shorter = earlier.path.size() <= operand.path.size();
            const std::string* shorter = earlier_shorter ? &earlier.path : &operand.path;
            const std::string* longer = earlier_shorter ? &operand.path : &earlier.path;
            bool inside = longer->starts_with(*shorter) &&
                          (longer->size() == shorter->size() || (*longer)[shorter->size()] == '.');
            if (inside) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0292",
                     earlier.path == operand.path
                         ? "'" + operand.path + "' appears twice in this extent"
                         : "'" + *longer + "' is part of '" + *shorter + "' in this extent",
                     node(child).span,
                     {{node(earlier.syntax).span, "first named here"}},
                     {"name each span or collection once"},
                     {}});
                return false;
            }
        }
        operands.push_back(operand);
    }
    if (operands.empty() && !syntax.operand()) {
        error(id, "E0292", "an extent needs operands or a count");
        return false;
    }
    // The brand is a rigid parameter of the body alone.
    sem::GenericParameter parameter;
    parameter.syntax = id;
    parameter.name = syntax.name;
    parameter.brand = true;
    auto brand_id = sem_.types.parameter(std::move(parameter), name(syntax.name));
    auto brand = sem_.types.parameter(brand_id).type;

    const auto prefix = "$extent_" + std::to_string(id.value) + "_";
    auto add = [&](Node n) {
        ++iteration_nodes_;
        auto result = c_.ast.add(std::move(n));
        sem_.info.resize(c_.ast.size());
        return result;
    };
    auto named = [&](NodeKind kind, Atom atom, SourceSpan span) {
        Node n{kind, span};
        n.name = atom;
        return add(std::move(n));
    };
    auto binding = [&](Atom atom, NodeId value, SourceSpan span, uint32_t offset) {
        Node n{NodeKind::Binding, span};
        n.name = atom;
        n.name_offset = offset;
        n.set_initializer(value);
        return add(std::move(n));
    };
    auto hidden = [&](std::string_view suffix, std::vector<NodeId> values, SourceSpan span) {
        std::vector<NodeId> arguments;
        for (auto value : values) {
            Node argument{NodeKind::Argument, span};
            argument.set_operand(value);
            arguments.push_back(add(std::move(argument)));
        }
        Node call{NodeKind::Call, span};
        call.set_callee(named(NodeKind::Name, c_.atoms.intern(prefix + std::string(suffix)), span));
        call.children = c_.ast.list(arguments);
        return add(std::move(call));
    };
    auto view_operand = [&](const Operand& operand) {
        auto value = operand.name;
        if (operand.writable) {
            Node exclusive{NodeKind::Unary, node(operand.syntax).span};
            exclusive.op = TokenKind::Amp;
            exclusive.set_operand(operand.name);
            value = add(std::move(exclusive));
        }
        return value;
    };
    std::vector<NodeId> statements;
    auto extent_binding = [&](NodeId count, bool checked) {
        auto make = hidden("make", {count}, extent_span);
        extent_hidden_[make.value] = {true, checked, false, brand, false};
        auto extent = binding(syntax.name, make, extent_span, syntax.name_offset);
        extent_binders_.insert(extent.value);
        statements.push_back(extent);
    };
    if (syntax.operand()) {
        extent_binding(syntax.operand(), true);
    }
    std::vector<PathAlias> aliases;
    for (size_t i = 0; i < operands.size(); ++i) {
        const auto& operand = operands[i];
        auto span = node(operand.syntax).span;
        auto atom = node(operand.name).name;
        if (node(operand.name).kind == NodeKind::Member) {
            atom = c_.atoms.intern(operand.path);
            aliases.push_back({operand.path, atom, operand.root});
        }
        if (i == 0) {
            auto view = hidden("first", {view_operand(operand)}, span);
            extent_hidden_[view.value] = {false, false, false, brand, operand.writable};
            statements.push_back(binding(atom, view, span, node(operand.name).name_offset));
            Node member{NodeKind::Member, span};
            member.name = c_.atoms.intern("count");
            member.set_base(named(NodeKind::Name, atom, span));
            extent_binding(add(std::move(member)), false);
            continue;
        }
        Node callee{NodeKind::Member, span};
        callee.name = c_.atoms.intern(operand.writable ? "mutable_view" : "view");
        callee.set_base(named(NodeKind::Name, syntax.name, span));
        Node argument{NodeKind::Argument, span};
        argument.set_operand(view_operand(operand));
        Node call{NodeKind::Call, span};
        call.set_callee(add(std::move(callee)));
        call.children = c_.ast.list({add(std::move(argument))});
        statements.push_back(
            binding(atom, add(std::move(call)), span, node(operand.name).name_offset));
    }
    statements.push_back(syntax.body());
    Node expanded{NodeKind::Block, syntax.span};
    expanded.children = c_.ast.list(statements);
    auto block_id = add(std::move(expanded));
    sem_.extent_expansions[id.value] = block_id;
    generic_context_.push_back(brand_id);
    auto live = path_aliases_.size();
    path_aliases_.insert(path_aliases_.end(), aliases.begin(), aliases.end());
    bool returns = false;
    try {
        returns = block(block_id);
    } catch (...) {
        generic_context_.pop_back();
        path_aliases_.resize(live);
        throw;
    }
    generic_context_.pop_back();
    path_aliases_.resize(live);
    return returns;
}
std::string Collector::path_spelling(NodeId id) {
    if (!id) {
        return {};
    }
    if (node(id).kind == NodeKind::Name) {
        return name(node(id).name);
    }
    if (node(id).kind != NodeKind::Member || !node(id).name || (node(id).marks & Reflected)) {
        return {};
    }
    auto base = path_spelling(node(id).base());
    return base.empty() ? base : base + "." + name(node(id).name);
}
uint32_t Collector::path_alias(NodeId id) {
    if (path_aliases_.empty()) {
        return 0;
    }
    auto spelling = path_spelling(id);
    for (auto alias = path_aliases_.rbegin(); alias != path_aliases_.rend(); ++alias) {
        if (alias->path != spelling) {
            continue;
        }
        for (auto scope = scopes_.rbegin(); scope != scopes_.rend(); ++scope) {
            if (auto found = scope->find(alias->atom.value); found != scope->end()) {
                return found->second;
            }
            if (scope->contains(alias->root.value) ||
                scope->constants.contains(alias->root.value) ||
                scope->builders.contains(alias->root.value) ||
                scope->rows.contains(alias->root.value)) {
                return 0;
            }
        }
        return 0;
    }
    return 0;
}
sem::TypeId Collector::extent_make(NodeId id) {
    const auto& made = extent_hidden_.at(id.value);
    auto arguments = c_.ast.children(id);
    auto value = node(arguments[0]).operand();
    auto count = expression(value, sem_.types.named("Int"));
    if (!count) {
        return {};
    }
    if (count != sem_.types.named("Int")) {
        c_.diagnostics.emit({Severity::Error,
                             "E0292",
                             "an extent's count is an Int, found '" + type_name(count) + "'",
                             node(value).span,
                             {},
                             {"convert the count explicitly, as in Int(value)"},
                             {}});
        return {};
    }
    info(id).resolution = sem::Resolution::ExtentMake;
    sem_.extent_makes[id.value] = made.checked;
    return info(id).type =
               sem_.types.apply(made.index ? sem_.index_definition : sem_.extent_definition,
                                {sem::Argument{made.brand, {}}});
}
NodeId Collector::extent_indices(NodeId source, sem::TypeId type) {
    const auto& syntax = node(source);
    if (syntax.kind != NodeKind::Call || !c_.ast.children(source).empty() || !type) {
        return {};
    }
    const auto& callee = node(syntax.callee());
    if (callee.kind != NodeKind::Member || name(callee.name) != "indices" || !callee.base()) {
        return {};
    }
    auto brand = extent_brand(info(callee.base()).type);
    return brand && sem_.types.brand(brand) ? callee.base() : NodeId{};
}
bool Collector::check_extent_iteration(NodeId id, NodeId source) {
    const auto syntax = node(id);
    auto extent = extent_indices(source, info(source).type);
    auto brand = extent_brand(info(extent).type);
    auto span = node(source).span;
    auto add = [&](Node n) {
        ++iteration_nodes_;
        auto result = c_.ast.add(std::move(n));
        sem_.info.resize(c_.ast.size());
        return result;
    };
    const auto counter = c_.atoms.intern("$extent_index_" + std::to_string(id.value));
    Node zero{NodeKind::Integer, span};
    auto lower = add(std::move(zero));
    info(lower).type = sem_.types.named("Int");
    info(lower).constant = true;
    info(lower).integer = 0;
    inferred_inputs_.insert(lower.value);
    Node count{NodeKind::Member, span};
    count.name = c_.atoms.intern("count");
    count.set_base(extent);
    Node range{NodeKind::Binary, span};
    range.op = TokenKind::RangeOpen;
    range.set_lhs(lower);
    range.set_rhs(add(std::move(count)));
    Node reference{NodeKind::Name, span};
    reference.name = counter;
    Node argument{NodeKind::Argument, span};
    argument.set_operand(add(std::move(reference)));
    Node callee{NodeKind::Name, span};
    callee.name = c_.atoms.intern("$extent_index");
    Node make{NodeKind::Call, span};
    make.set_callee(add(std::move(callee)));
    make.children = c_.ast.list({add(std::move(argument))});
    auto index = add(std::move(make));
    extent_hidden_[index.value] = {false, false, true, brand, false};
    NodeId body, user_binding;
    if (!syntax.loop_pattern() || node(syntax.loop_pattern()).kind == NodeKind::PatternBinding) {
        Node binding{NodeKind::Binding,
                     syntax.loop_pattern() ? node(syntax.loop_pattern()).span : syntax.span};
        binding.name = syntax.name;
        binding.name_offset = syntax.name_offset;
        binding.marks = syntax.marks & Mutable;
        binding.set_initializer(index);
        user_binding = add(std::move(binding));
        Node block{NodeKind::Block, span};
        block.children = c_.ast.list({user_binding, syntax.body()});
        body = add(std::move(block));
    } else {
        Node arm{NodeKind::SwitchArm, node(syntax.loop_pattern()).span};
        arm.children = c_.ast.list({syntax.loop_pattern()});
        arm.set_body(syntax.body());
        Node selection{NodeKind::Switch, arm.span};
        selection.op = TokenKind::For;
        selection.set_operand(index);
        selection.children = c_.ast.list({add(std::move(arm))});
        Node block{NodeKind::Block, span};
        block.children = c_.ast.list({add(std::move(selection))});
        body = add(std::move(block));
    }
    Node loop{NodeKind::For, syntax.span};
    loop.name = counter;
    loop.label = syntax.label;
    loop.set_condition(add(std::move(range)));
    loop.set_body(body);
    auto expanded_loop = add(std::move(loop));
    Node expanded{NodeKind::Block, syntax.span};
    expanded.children = c_.ast.list({expanded_loop});
    auto expanded_id = add(std::move(expanded));
    sem_.iteration_bodies[id.value] = expanded_id;
    auto returns = block(expanded_id);
    if (user_binding && info(user_binding).target) {
        auto local = info(user_binding).target;
        info(id).type = info(user_binding).type;
        info(id).target = local;
        sem_.functions[function_.value].bindings[id.value] = local;
        if (syntax.loop_pattern()) {
            info(syntax.loop_pattern()) = info(user_binding);
            sem_.functions[function_.value].bindings[syntax.loop_pattern().value] = local;
        }
    }
    return returns;
}
sem::TypeId Collector::extent_view(NodeId id, NodeId receiver, sem::TypeId brand, bool writable) {
    auto arguments = c_.ast.children(id);
    const char* spelling = writable ? "mutable_view" : "view";
    if (arguments.size() != 1 || node(arguments[0]).name) {
        error(id, "E0207", std::string("'") + spelling + "' takes one unlabeled argument");
        for (auto argument : arguments) {
            expression(node(argument).operand());
        }
        return {};
    }
    auto value = node(arguments[0]).operand();
    bool exclusive = node(value).kind == NodeKind::Unary && node(value).op == TokenKind::Amp;
    if (writable != exclusive) {
        error(value, "E0207",
              writable
                  ? "pass the storage of a mutable view using '&'"
                  : "a view borrows its operand; write 'mutable_view(&x)' to write through it");
        return {};
    }
    if (exclusive) {
        value = node(value).operand();
    }
    auto base = expression(value);
    if (!base) {
        return {};
    }
    auto kind = sem_.types[base].kind;
    sem::TypeId element;
    if (kind == sem::TypeKind::Span) {
        const auto span = sem_.types.span(base);
        if (writable && !span.writable) {
            error(value, "E0206", "a mutable view requires a WriteSpan or mutable storage");
            return {};
        }
        if (writable && !info(value).place) {
            error(value, "E0216", "a mutable view of a span requires a named WriteSpan");
            return {};
        }
        element = span.element;
        info(id).target = 0;
    } else if (kind == sem::TypeKind::Array) {
        if (!info(value).place || (writable && !info(value).writable)) {
            error(value, writable ? "E0206" : "E0216",
                  writable ? "a mutable view requires mutable storage; declare it with 'var'"
                           : "a view of a fixed array borrows named storage");
            return {};
        }
        if (writable) {
            mark_written(value);
        }
        element = sem_.types.array(base).element;
        info(id).target = 0;
    } else {
        auto operation = writable ? OperatorKind::MutableSpan : OperatorKind::Span;
        if (!operator_available(OperatorKind::Span, base) ||
            (writable && !operator_available(OperatorKind::MutableSpan, base))) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0292",
                 "an extent views a span, a fixed array or a contiguous collection, found '" +
                     type_name(base) + "'",
                 node(value).span,
                 {},
                 {writable
                      ? "'" + type_name(base) + "' must conform to core.MutableContiguousCollection"
                      : "'" + type_name(base) + "' must conform to core.ContiguousCollection"},
                 {}});
            return {};
        }
        if (!info(value).place) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0216",
                                 "an extent view borrows named storage",
                                 node(value).span,
                                 {},
                                 {"bind the collection with 'let' or 'var' first"},
                                 {}});
            return {};
        }
        if (writable && !info(value).writable) {
            error(value, "E0206", "a mutable view requires mutable storage; declare it with 'var'");
            return {};
        }
        if (constant_context_ || query_context_) {
            error(id, "E0351", "an extent view cannot run at compile time");
            return {};
        }
        if (writable) {
            mark_written(value);
        }
        element = requirement_element(operation, base);
        record_requirement_call(id, sem::Resolution::ExtentView, operation, base);
    }
    if (!element) {
        return {};
    }
    info(id).resolution = sem::Resolution::ExtentView;
    std::string text(c_.sources.text(node(value).span));
    if (text.size() > 60) {
        text = "the operand";
    }
    std::replace(text.begin(), text.end(), '\n', ' ');
    const auto& extent_name = sem_.types[brand].name;
    sem_.extent_views[id.value] = {receiver, value,
                                   "extent " + extent_name + ": " + text +
                                       ".count == " + extent_name + ".count"};
    return info(id).type = sem_.types.span(element, writable, brand);
}
} // namespace yugo::detail
