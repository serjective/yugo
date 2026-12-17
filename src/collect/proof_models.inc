TypeId model_outcome_type(const std::string& name, const std::vector<TypeId>& payloads) {
    std::vector<LogicalVariant> variants;
    if (name == "Optional") {
        variants.push_back({"none", p_.record("Optional.none", {})});
        variants.push_back({"some", p_.record("Optional.some", {{"0", payloads.at(0)}})});
    } else {
        variants.push_back({"ok", p_.record("Result.ok", {{"0", payloads.at(0)}})});
        variants.push_back({"err", p_.record("Result.err", {{"0", payloads.at(1)}})});
    }
    return p_.enumeration(name, std::move(variants));
}
std::vector<LogicalVariant> model_variants(TypeId type) {
    const auto logical = p_.types.at(type.value);
    if (logical.kind == TypeKind::Enum) {
        return p_.enumerations.at(logical.aggregate).variants;
    }
    if (logical.native && c_.semantics.types[logical.native].kind == sem::TypeKind::Enum) {
        std::vector<LogicalVariant> variants;
        for (const auto& variant : c_.semantics.types.enumeration(logical.native).variants) {
            variants.push_back({variant.name, native(variant.payload)});
        }
        return variants;
    }
    return {};
}
std::vector<LogicalField> model_fields(TypeId type) {
    const auto logical = p_.types.at(type.value);
    if (logical.kind == TypeKind::Record) {
        return p_.records.at(logical.aggregate).fields;
    }
    std::vector<LogicalField> fields;
    for (const auto& field : c_.semantics.types.record(logical.native).fields) {
        fields.push_back({field.name, native(field.type)});
    }
    return fields;
}
TypeId model_named_type(const std::string& text, NodeId where, std::span<const NodeId> arguments) {
    auto found = model_types_.end();
    if (!model_scope_.empty()) {
        found = model_types_.find(model_scope_ + "." + text);
    }
    if (found == model_types_.end()) {
        found = model_types_.find(qualified(text, where));
    }
    if (found == model_types_.end()) {
        found = model_types_.find(text);
    }
    if (found == model_types_.end()) {
        return {};
    }
    if (arguments.empty()) {
        return found->second;
    }
    auto owner = found->first.substr(0, found->first.rfind('.'));
    auto model = c_.models->names.find(owner);
    if (model == c_.models->names.end()) {
        model_error(where, "use a model's local logical types without type arguments");
    }
    const auto generics = c_.models->models[model->second.value].generics;
    if (generics.size() != arguments.size()) {
        model_error(where, "logical record type argument count does not match");
    }
    sem::Substitution bindings;
    for (size_t i = 0; i < arguments.size(); ++i) {
        auto type = native_type(annotation(arguments[i]));
        if (!type || type == sem::builtin(mir::Builtin::Void)) {
            model_error(arguments[i], "logical record arguments require value types");
        }
        bindings.emplace(generics[i].value, sem::Argument{type, {}});
    }
    return substitute(found->second, bindings);
}
[[noreturn]] void model_error(NodeId where, std::string message, std::string code = "E0416") {
    c_.diagnostics.error(std::move(code), node(where).span, std::move(message));
    throw InvalidSpecification{};
}
ExprId model_boolean(bool value, SourceSpan span) {
    Expression e;
    e.kind = ExprKind::Boolean;
    e.type = bool_type;
    e.literal = value ? "true" : "false";
    e.span = span;
    return add(std::move(e));
}
ExprId model_binary(TokenKind op, ExprId a, ExprId b, SourceSpan span) {
    Expression e;
    e.kind = ExprKind::Binary;
    e.type = bool_type;
    e.op = op;
    e.arguments = {a, b};
    e.span = span;
    return add(std::move(e));
}
ExprId model_conjunction(std::span<const ExprId> expressions, SourceSpan span) {
    auto value = model_boolean(true, span);
    for (auto expression : expressions) {
        value = model_binary(TokenKind::AndAnd, value, expression, span);
    }
    return value;
}
ExprId model_reference(VariableId variable, SourceSpan span) {
    Expression e;
    e.kind = ExprKind::Variable;
    e.type = p_.variables.at(variable.value).type;
    e.variable = variable;
    e.span = span;
    return add(std::move(e));
}
ExprId model_field(ExprId value, uint32_t field, SourceSpan span) {
    auto type = p_.expressions.at(value.value).type;
    Expression e;
    e.kind = ExprKind::Field;
    e.type = p_.records.at(p_.types.at(type.value).aggregate).fields.at(field).type;
    e.index = field;
    e.arguments = {value};
    e.span = span;
    return add(std::move(e));
}
void model_return(FunctionId id, ExprId value) {
    Statement returned;
    returned.kind = StmtKind::Return;
    returned.expression = value;
    returned.span = p_.functions[id.value].span;
    auto result = add(std::move(returned));
    Statement block;
    block.kind = StmtKind::Block;
    block.span = p_.functions[id.value].span;
    block.children = {result};
    p_.functions[id.value].body = add(std::move(block));
}
FunctionId model_function(std::string name, NodeId declaration, TypeId result) {
    if (p_.names.contains(name) || c_.semantics.names.contains(name)) {
        model_error(declaration, "duplicate logical declaration '" + name + "'");
    }
    Function f;
    f.name = std::move(name);
    f.span = node(declaration).span;
    f.declaration = declaration;
    f.mode = Mode::Specification;
    f.result = result;
    auto id = FunctionId{static_cast<uint32_t>(p_.functions.size())};
    p_.names.emplace(f.name, id);
    p_.functions.push_back(std::move(f));
    generated_models_.insert(id.value);
    return id;
}
void model_type_scope(const Model& model) {
    model_scope_ = model.name;
    type_parameters_.clear();
    for (auto parameter : model.generics) {
        const auto& generic = c_.semantics.types.parameter(parameter);
        type_parameters_[generic.display_name] = generic.type;
    }
}
bool model_value_type(TypeId id, unsigned depth = 0) {
    if (depth > 256) {
        throw std::length_error("model value type nesting exceeds 256");
    }
    const auto& type = p_.types.at(id.value);
    switch (type.kind) {
    case TypeKind::Void:
        return false;
    case TypeKind::Native:
        return !c_.semantics.types.scoped(type.native);
    case TypeKind::Sequence:
        return model_value_type(type.element, depth + 1);
    case TypeKind::Record:
        for (const auto& field : p_.records.at(type.aggregate).fields) {
            if (!model_value_type(field.type, depth + 1)) {
                return false;
            }
        }
        return true;
    case TypeKind::Enum:
        for (const auto& variant : p_.enumerations.at(type.aggregate).variants) {
            if (!model_value_type(variant.payload, depth + 1)) {
                return false;
            }
        }
        return true;
    default:
        return true;
    }
}
void collect_model_headers() {
    c_.models = std::make_shared<ModelProgram>();
    for (auto declaration : c_.active_declarations()) {
        model_scope_.clear();
        if (node(declaration).kind == NodeKind::SpecRefinement) {
            for (auto binding : c_.ast.children(declaration)) {
                if (node(binding).kind == NodeKind::ModelBinding) {
                    model_executables_.insert(
                        qualified(spelling(node(binding).annotation()), binding));
                }
            }
            continue;
        }
        if (node(declaration).kind != NodeKind::SpecModel) {
            continue;
        }
        try {
            const auto syntax = node(declaration);
            if (syntax.modifiers & ~(Specification | Public | Private | Internal)) {
                model_error(declaration, "a model accepts only visibility modifiers");
            }
            Model model;
            model.name = module(declaration) + "." + name(syntax.name);
            model_scope_ = model.name;
            model.span = syntax.span;
            model.declaration = declaration;
            if (c_.models->names.contains(model.name) || c_.semantics.names.contains(model.name) ||
                c_.semantics.types.named(model.name)) {
                model_error(declaration, "duplicate model name '" + model.name + "'");
            }
            Function generics;
            generics.name = model.name;
            type_parameters_.clear();
            logical_generics(declaration, generics);
            model.generics = generics.generics;
            for (auto member : c_.ast.children(declaration)) {
                if (node(member).kind != NodeKind::Struct) {
                    continue;
                }
                if (node(member).generics.count || node(member).contracts.count ||
                    node(member).constraints.count) {
                    model_error(
                        member,
                        "logical records inherit model type parameters and have value fields only");
                }
                std::vector<LogicalField> fields;
                std::set<std::string> names;
                for (auto field : c_.ast.children(member)) {
                    if (node(field).kind != NodeKind::Field || node(field).initializer()) {
                        model_error(
                            field,
                            "logical records contain typed fields without defaults or methods");
                    }
                    auto field_name = name(node(field).name);
                    auto type = annotation(node(field).annotation());
                    if (!model_value_type(type) || !names.insert(field_name).second) {
                        model_error(field,
                                    "logical record fields require distinct names and value types");
                    }
                    fields.push_back({field_name, type});
                }
                auto record_name = model.name + "." + name(node(member).name);
                if (name(node(member).name) == "State") {
                    model_error(member, "State is the model's generated state record");
                }
                if (!model_types_.emplace(record_name, p_.record(record_name, std::move(fields)))
                         .second) {
                    model_error(member, "duplicate logical record name");
                }
            }
            NodeId state;
            std::set<std::string> field_names;
            std::vector<LogicalField> fields;
            for (auto member : c_.ast.children(declaration)) {
                if (node(member).kind != NodeKind::ModelState) {
                    continue;
                }
                if (state) {
                    model_error(member, "a model has at most one state declaration");
                }
                state = member;
                for (auto field : c_.ast.children(member)) {
                    auto spelling = name(node(field).name);
                    auto type = annotation(node(field).annotation());
                    if (!field_names.insert(spelling).second || !model_value_type(type)) {
                        model_error(field, "model fields must have distinct names and value types");
                    }
                    fields.push_back({spelling, type});
                    model.fields.push_back({spelling, type, node(field).span, field});
                }
            }
            model.state = p_.record(model.name + ".State", std::move(fields));
            model_types_.emplace(model.name + ".State", model.state);
            auto id = ModelId{static_cast<uint32_t>(c_.models->models.size())};
            c_.models->names.emplace(model.name, id);
            model.invariant = model_function(model.name + ".valid", declaration, bool_type);
            auto& invariant = p_.functions[model.invariant.value];
            invariant.generics = model.generics;
            invariant.parameters = {variable("before", model.state, syntax.span)};
            invariant.labels = {"_"};
            for (auto member : c_.ast.children(declaration)) {
                if (node(member).kind != NodeKind::ModelPredicate) {
                    continue;
                }
                auto predicate =
                    model_function(model.name + "." + name(node(member).name), member, bool_type);
                auto& definition = p_.functions[predicate.value];
                definition.generics = model.generics;
                for (auto parameter : c_.ast.children(member)) {
                    if (node(parameter).modifiers || node(parameter).initializer()) {
                        model_error(parameter,
                                    "predicate inputs are immutable values without defaults");
                    }
                    auto type = annotation(node(parameter).annotation());
                    if (type == void_type) {
                        model_error(parameter, "a predicate input requires a value type");
                    }
                    definition.parameters.push_back(
                        variable(name(node(parameter).name), type, node(parameter).span));
                    definition.labels.push_back(name(node(parameter).label));
                }
                model.predicates.push_back(predicate);
            }
            std::set<std::string> operations;
            for (auto member : c_.ast.children(declaration)) {
                if (node(member).kind == NodeKind::Contract) {
                    model.invariant_syntax = member;
                }
                if (node(member).kind == NodeKind::ModelState ||
                    node(member).kind == NodeKind::Contract ||
                    node(member).kind == NodeKind::Struct ||
                    node(member).kind == NodeKind::ModelPredicate) {
                    continue;
                }
                if (node(member).kind != NodeKind::ModelOperation) {
                    model_error(member, "expected state, invariant, or operation in a model");
                }
                ModelOperation op;
                op.name = name(node(member).name);
                op.span = node(member).span;
                op.model = id;
                op.declaration = member;
                if (!operations.insert(op.name).second) {
                    model_error(member, "duplicate model operation '" + op.name + "'");
                }
                op.result = annotation(node(member).return_type());
                op.relation = model_function(model.name + "." + op.name, member, bool_type);
                op.before = variable("before", model.state, op.span);
                op.after = variable("after", model.state, op.span);
                auto& relation = p_.functions[op.relation.value];
                relation.generics = model.generics;
                relation.parameters = {op.before, op.after};
                for (auto parameter : c_.ast.children(member)) {
                    if (node(parameter).modifiers || node(parameter).initializer()) {
                        model_error(parameter,
                                    "model inputs are immutable values without defaults");
                    }
                    auto type = annotation(node(parameter).annotation());
                    if (type == void_type) {
                        model_error(parameter, "a model input requires a value type");
                    }
                    auto v = variable(name(node(parameter).name), type, node(parameter).span);
                    op.parameters.push_back(v);
                    relation.parameters.push_back(v);
                }
                if (op.result != void_type) {
                    op.returned = variable("result", op.result, op.span);
                    relation.parameters.push_back(op.returned);
                }
                relation.labels.resize(relation.parameters.size(), "_");
                auto index = OperationId{static_cast<uint32_t>(c_.models->operations.size())};
                model.operations.push_back(index);
                c_.models->operations.push_back(std::move(op));
            }
            c_.models->models.push_back(std::move(model));
        } catch (InvalidSpecification&) {
        }
    }
    type_parameters_.clear();
    model_scope_.clear();
}
struct ModelPath {
    ExprId guard;
    std::vector<ExprId> updates, predicates;
    std::vector<bool> covered;
    std::map<std::string, ExprId> locals;
    bool returned = false;
};
std::string model_outcome(NodeId pattern, ExprId result, ModelPath& path) {
    const auto syntax = node(pattern);
    if (syntax.kind == NodeKind::PatternLiteral) {
        auto literal = expression(syntax.operand(), p_.expressions[result.value].type);
        expect(literal, p_.expressions[result.value].type, pattern);
        path.guard = model_binary(TokenKind::AndAnd, path.guard,
                                  model_binary(TokenKind::EqualEqual, result, literal, syntax.span),
                                  syntax.span);
        return p_.expressions[literal.value].literal;
    }
    auto variants = model_variants(p_.expressions[result.value].type);
    if (syntax.kind != NodeKind::PatternConstructor || variants.empty()) {
        model_error(pattern, "spell a Boolean or enum outcome explicitly", "E0418");
    }
    auto found = std::find_if(variants.begin(), variants.end(), [&](const auto& variant) {
        return variant.name == name(syntax.name);
    });
    if (found == variants.end()) {
        model_error(pattern, "unknown operation outcome", "E0418");
    }
    auto variant = static_cast<uint32_t>(found - variants.begin());
    Expression test;
    test.kind = ExprKind::IsVariant;
    test.type = bool_type;
    test.index = variant;
    test.arguments = {result};
    test.span = syntax.span;
    path.guard = model_binary(TokenKind::AndAnd, path.guard, add(std::move(test)), syntax.span);
    auto fields = model_fields(found->payload);
    auto patterns = c_.ast.children(pattern);
    if (fields.size() != patterns.size()) {
        model_error(pattern, "outcome payload count does not match", "E0418");
    }
    Expression payload;
    payload.kind = ExprKind::Payload;
    payload.type = found->payload;
    payload.index = variant;
    payload.arguments = {result};
    payload.span = syntax.span;
    auto value = add(std::move(payload));
    for (uint32_t i = 0; i < fields.size(); ++i) {
        auto binding = patterns[i];
        if (node(binding).kind == NodeKind::PatternField) {
            if (node(binding).name) {
                model_error(binding, "model outcome payloads are positional", "E0418");
            }
            binding = node(binding).operand();
        }
        if (node(binding).kind == NodeKind::PatternWildcard) {
            continue;
        }
        if (node(binding).kind != NodeKind::PatternBinding || (node(binding).marks & Mutable)) {
            model_error(binding, "model outcome payloads use immutable names", "E0418");
        }
        Expression field;
        field.kind = ExprKind::Field;
        field.type = fields[i].type;
        field.index = i;
        field.arguments = {value};
        field.span = node(binding).span;
        auto spelling = name(node(binding).name);
        if (lookup(spelling) || !path.locals.emplace(spelling, add(std::move(field))).second) {
            model_error(binding, "duplicate outcome payload name", "E0418");
        }
    }
    return found->name;
}
bool model_mentions(ExprId id, VariableId variable, unsigned depth = 0) {
    if (depth > 256) {
        throw std::length_error("model dependency nesting exceeds 256");
    }
    const auto expression = p_.expressions.at(id.value);
    if (expression.kind == ExprKind::Variable && expression.variable == variable) {
        return true;
    }
    return std::any_of(expression.arguments.begin(), expression.arguments.end(),
                       [&](auto child) { return model_mentions(child, variable, depth + 1); });
}
uint32_t model_field_index(const Model& model, NodeId field) {
    const auto spelling = name(node(field).name);
    for (uint32_t i = 0; i < model.fields.size(); ++i) {
        if (model.fields[i].name == spelling) {
            c_.models->references[field.value] = model.fields[i].declaration;
            return i;
        }
    }
    model_error(field, "unknown model field '" + spelling + "'", "E0418");
}
void model_exhaustive(TypeId type, size_t count, NodeId where) {
    size_t expected = type == bool_type ? 2 : model_variants(type).size();
    if (!expected || count != expected) {
        model_error(where, "model cases must cover every Boolean or enum variant", "E0418");
    }
}
StmtId model_switch_statement(NodeId id, ExprId value) {
    auto type = p_.expressions[value.value].type;
    Statement block;
    block.kind = StmtKind::Block;
    block.span = node(id).span;
    auto subject = variable("$model_switch", type, node(id).span);
    Statement save;
    save.kind = StmtKind::Let;
    save.variable = subject;
    save.expression = value;
    save.span = node(id).span;
    block.children.push_back(add(std::move(save)));
    auto selected = model_reference(subject, node(id).span);
    std::vector<std::pair<ExprId, StmtId>> arms;
    std::set<std::string> tags;
    for (auto arm : c_.ast.children(id)) {
        auto patterns = c_.ast.children(arm);
        if (patterns.size() != 1 || node(arm).pattern_guard()) {
            model_error(arm, "logical outcome switches use one explicit case per arm");
        }
        ModelPath path;
        path.guard = model_boolean(true, node(arm).span);
        auto tag = model_outcome(patterns[0], selected, path);
        if (!tags.insert(tag).second) {
            model_error(arm, "duplicate logical outcome case");
        }
        scopes_.push_back(path.locals);
        arms.emplace_back(path.guard, statement(node(arm).body()));
        scopes_.pop_back();
    }
    model_exhaustive(type, tags.size(), id);
    auto tail = arms.back().second;
    for (size_t i = arms.size() - 1; i > 0; --i) {
        Statement branch;
        branch.kind = StmtKind::If;
        branch.expression = arms[i - 1].first;
        branch.children = {arms[i - 1].second, tail};
        branch.span = node(id).span;
        tail = add(std::move(branch));
    }
    block.children.push_back(tail);
    return add(std::move(block));
}
std::vector<ModelPath> model_paths(NodeId block, std::vector<ModelPath> paths, const Model& model,
                                   const ModelOperation& op) {
    Depth depth(*this, block);
    auto statements =
        node(block).kind == NodeKind::Block
            ? std::vector<NodeId>(c_.ast.children(block).begin(), c_.ast.children(block).end())
            : std::vector<NodeId>{block};
    auto first_case = std::find_if(statements.begin(), statements.end(), [&](auto id) {
        return node(id).kind == NodeKind::ModelOutcome;
    });
    std::vector<NodeId> outcomes(first_case, statements.end());
    statements.erase(first_case, statements.end());
    if (!outcomes.empty()) {
        if (!op.returned || std::any_of(outcomes.begin(), outcomes.end(), [&](auto id) {
                return node(id).kind != NodeKind::ModelOutcome;
            })) {
            model_error(block, "outcome cases end an operation block with a result", "E0418");
        }
    }
    for (auto statement : statements) {
        std::vector<ModelPath> next;
        for (auto path : paths) {
            scopes_.push_back(path.locals);
            const auto syntax = node(statement);
            if (syntax.kind == NodeKind::Block) {
                auto children = model_paths(statement, {path}, model, op);
                next.insert(next.end(), children.begin(), children.end());
            } else if (syntax.kind == NodeKind::Switch) {
                auto value = expression(syntax.operand());
                if (model_mentions(value, op.after) ||
                    (op.returned && model_mentions(value, op.returned))) {
                    model_error(statement, "model dispatch uses entry state and inputs", "E0418");
                }
                std::set<std::string> tags;
                for (auto arm : c_.ast.children(statement)) {
                    auto branch = path;
                    auto tag = model_outcome(c_.ast.children(arm).front(), value, branch);
                    if (!tags.insert(tag).second) {
                        model_error(arm, "duplicate model dispatch case", "E0418");
                    }
                    auto children = model_paths(node(arm).body(), {branch}, model, op);
                    next.insert(next.end(), children.begin(), children.end());
                }
                model_exhaustive(p_.expressions[value.value].type, tags.size(), statement);
            } else if (syntax.kind == NodeKind::If) {
                auto condition = expression(syntax.condition(), bool_type);
                expect(condition, bool_type, statement);
                auto yes = path;
                yes.guard = model_binary(TokenKind::AndAnd, path.guard, condition, syntax.span);
                auto children = model_paths(syntax.body(), {yes}, model, op);
                next.insert(next.end(), children.begin(), children.end());
                Expression negation;
                negation.kind = ExprKind::Unary;
                negation.op = TokenKind::Bang;
                negation.type = bool_type;
                negation.arguments = {condition};
                negation.span = syntax.span;
                path.guard = model_binary(TokenKind::AndAnd, path.guard, add(std::move(negation)),
                                          syntax.span);
                if (syntax.else_body()) {
                    auto others = model_paths(syntax.else_body(), {path}, model, op);
                    next.insert(next.end(), others.begin(), others.end());
                } else {
                    next.push_back(std::move(path));
                }
            } else if (syntax.kind == NodeKind::ModelBinding) {
                if (std::any_of(path.covered.begin(), path.covered.end(),
                                [](bool covered) { return covered; }) ||
                    path.returned) {
                    model_error(statement, "apply covers the whole state and result exactly once",
                                "E0418");
                }
                auto call = syntax.body();
                if (node(call).kind != NodeKind::Call) {
                    model_error(statement, "apply requires an operation call", "E0418");
                }
                auto operation_name = spelling(node(call).callee());
                auto found =
                    std::find_if(model.operations.begin(), model.operations.end(), [&](auto id) {
                        return c_.models->operations[id.value].name == operation_name;
                    });
                if (found == model.operations.end()) {
                    model_error(call, "unknown applied operation '" + operation_name + "'",
                                "E0418");
                }
                const auto applied = c_.models->operations[found->value];
                c_.models->references[node(call).callee().value] = applied.declaration;
                if (applied.result != op.result) {
                    model_error(call, "applied operation must have the same result type", "E0418");
                }
                auto inputs = c_.ast.children(call);
                if (inputs.size() != applied.parameters.size()) {
                    model_error(call, "applied operation input count does not match", "E0418");
                }
                Expression relation;
                relation.kind = ExprKind::Call;
                relation.type = bool_type;
                relation.function = applied.relation;
                relation.span = syntax.span;
                relation.arguments = {lookup("before"), lookup("after")};
                for (size_t i = 0; i < inputs.size(); ++i) {
                    auto type = p_.variables[applied.parameters[i].value].type;
                    auto value = expression(node(inputs[i]).operand(), type);
                    expect(value, type, inputs[i]);
                    if (model_mentions(value, op.after) ||
                        (op.returned && model_mentions(value, op.returned))) {
                        model_error(inputs[i], "applied operation inputs use entry values",
                                    "E0418");
                    }
                    relation.arguments.push_back(value);
                }
                if (op.returned) {
                    relation.arguments.push_back(lookup("result"));
                }
                for (auto generic : model.generics) {
                    relation.type_arguments.push_back(c_.semantics.types.parameter(generic).type);
                }
                function().dependencies.push_back(applied.relation);
                path.predicates.push_back(add(std::move(relation)));
                std::fill(path.covered.begin(), path.covered.end(), true);
                path.returned = bool(op.returned);
                next.push_back(std::move(path));
            } else if (syntax.kind == NodeKind::Return) {
                if (syntax.modifiers & Become) {
                    model_error(statement, "a model operation cannot make a tail call", "E0418");
                }
                if (!op.returned || !syntax.operand() || path.returned) {
                    model_error(statement, "operation return must describe its result exactly once",
                                "E0418");
                }
                if (syntax.op == TokenKind::Where) {
                    auto predicate = expression(syntax.operand(), bool_type);
                    expect(predicate, bool_type, statement);
                    path.predicates.push_back(predicate);
                } else {
                    auto value = expression(syntax.operand(), op.result);
                    expect(value, op.result, statement);
                    if (model_mentions(value, op.returned)) {
                        model_error(statement, "an operation result cannot define itself", "E0418");
                    }
                    path.predicates.push_back(
                        model_binary(TokenKind::EqualEqual, lookup("result"), value, syntax.span));
                }
                path.returned = true;
                next.push_back(std::move(path));
            } else if (syntax.kind == NodeKind::Binding) {
                if ((syntax.marks & Mutable) || syntax.binding_pattern()) {
                    model_error(statement, "model locals are immutable named values");
                }
                auto type = syntax.annotation() ? annotation(syntax.annotation()) : TypeId{};
                auto value = expression(syntax.initializer(), type);
                if (model_mentions(value, op.after) ||
                    (op.returned && model_mentions(value, op.returned))) {
                    model_error(statement, "model locals use entry state and inputs; constrain "
                                           "final values in outcomes");
                }
                if (type) {
                    expect(value, type, statement);
                }
                if (lookup(name(syntax.name))) {
                    model_error(statement, "duplicate model binding '" + name(syntax.name) + "'");
                }
                path.locals.emplace(name(syntax.name), value);
                next.push_back(std::move(path));
            } else if (syntax.kind == NodeKind::ModelNext ||
                       syntax.kind == NodeKind::ModelPreserve) {
                auto fields = syntax.kind == NodeKind::ModelPreserve
                                  ? std::vector<NodeId>(c_.ast.children(statement).begin(),
                                                        c_.ast.children(statement).end())
                                  : std::vector<NodeId>{statement};
                for (auto field : fields) {
                    auto index = model_field_index(model, field);
                    if (path.covered[index]) {
                        model_error(field, "model field is covered more than once on this path",
                                    "E0418");
                    }
                    path.covered[index] = true;
                    if (syntax.kind == NodeKind::ModelNext && syntax.op == TokenKind::Where) {
                        auto predicate = expression(syntax.initializer(), bool_type);
                        expect(predicate, bool_type, field);
                        path.predicates.push_back(predicate);
                    } else {
                        auto value =
                            syntax.kind == NodeKind::ModelPreserve
                                ? model_field(lookup("before"), index, node(field).span)
                                : expression(syntax.initializer(), model.fields[index].type);
                        expect(value, model.fields[index].type, field);
                        if (model_mentions(value, op.after) ||
                            (op.returned && model_mentions(value, op.returned))) {
                            model_error(field,
                                        "simultaneous updates use entry state and inputs; use a "
                                        "where clause for relations",
                                        "E0418");
                        }
                        path.updates[index] = value;
                        auto target = model_field(lookup("after"), index, node(field).span);
                        path.predicates.push_back(
                            model_binary(TokenKind::EqualEqual, target, value, node(field).span));
                    }
                }
                next.push_back(std::move(path));
            } else if (syntax.kind == NodeKind::Contract && name(syntax.name) == "ensures") {
                for (auto predicate : c_.ast.children(statement)) {
                    auto value = expression(predicate, bool_type);
                    expect(value, bool_type, predicate);
                    path.predicates.push_back(value);
                }
                next.push_back(std::move(path));
            } else {
                model_error(statement, "unsupported statement in a model operation");
            }
            if (next.size() > 256) {
                model_error(statement, "model operation exceeds 256 paths");
            }
            scopes_.pop_back();
        }
        paths = std::move(next);
        if (paths.size() > 256) {
            model_error(statement, "model operation exceeds 256 paths");
        }
    }
    if (!outcomes.empty()) {
        std::vector<ModelPath> alternatives;
        for (const auto& input : paths) {
            std::set<std::string> tags;
            for (auto outcome : outcomes) {
                auto path = input;
                scopes_.push_back(path.locals);
                auto tag = model_outcome(c_.ast.children(outcome).front(), lookup("result"), path);
                if (!tags.insert(tag).second) {
                    model_error(outcome, "duplicate outcome case", "E0418");
                }
                scopes_.pop_back();
                scopes_.push_back(path.locals);
                if (node(outcome).condition()) {
                    auto condition = expression(node(outcome).condition(), bool_type);
                    expect(condition, bool_type, outcome);
                    path.guard =
                        model_binary(TokenKind::AndAnd, path.guard, condition, node(outcome).span);
                }
                path.returned = true;
                auto branches = model_paths(node(outcome).body(), {path}, model, op);
                alternatives.insert(alternatives.end(), branches.begin(), branches.end());
                scopes_.pop_back();
            }
            model_exhaustive(op.result, tags.size(), block);
        }
        if (alternatives.size() > 256) {
            model_error(block, "model operation exceeds 256 paths");
        }
        return alternatives;
    }
    return paths;
}
void collect_model_operations() {
    for (uint32_t index = 1; index < c_.models->models.size(); ++index) {
        auto& model = c_.models->models[index];
        try {
            model_type_scope(model);
            for (auto predicate : model.predicates) {
                check_function(predicate);
            }
            model_type_scope(model);
            function_ = model.invariant;
            scopes_ = {{}};
            postcondition_ = false;
            bind("before", model_reference(function().parameters[0], model.span),
                 model.declaration);
            std::vector<ExprId> invariants;
            for (auto member : c_.ast.children(model.declaration)) {
                if (node(member).kind == NodeKind::Contract) {
                    for (auto clause : c_.ast.children(member)) {
                        auto value = expression(clause, bool_type);
                        expect(value, bool_type, clause);
                        invariants.push_back(value);
                    }
                }
            }
            model_return(model.invariant, model_conjunction(invariants, model.span));
            for (auto operation : model.operations) {
                auto& op = c_.models->operations[operation.value];
                function_ = op.relation;
                scopes_ = {{}};
                postcondition_ = false;
                for (auto parameter : function().parameters) {
                    bind(p_.variables[parameter.value].name, model_reference(parameter, op.span),
                         op.declaration);
                }
                Expression valid;
                valid.kind = ExprKind::Call;
                valid.type = bool_type;
                valid.function = model.invariant;
                valid.arguments = {lookup("before")};
                valid.span = op.span;
                for (auto generic : model.generics) {
                    valid.type_arguments.push_back(c_.semantics.types.parameter(generic).type);
                }
                if (model.invariant_syntax) {
                    op.preconditions = {add(std::move(valid))};
                }
                function().dependencies.push_back(model.invariant);
                for (auto clause : c_.ast.children(node(op.declaration).contracts)) {
                    if (name(node(clause).name) != "requires") {
                        model_error(clause,
                                    "operation headers accept requires; put outcomes in the body");
                    }
                    for (auto input : c_.ast.children(clause)) {
                        auto value = expression(input, bool_type);
                        expect(value, bool_type, input);
                        if (model_mentions(value, op.after) ||
                            (op.returned && model_mentions(value, op.returned))) {
                            model_error(input, "operation requirements use entry state and inputs",
                                        "E0418");
                        }
                        op.preconditions.push_back(value);
                    }
                }
                ModelPath initial;
                initial.guard = model_boolean(true, op.span);
                initial.updates.resize(model.fields.size());
                initial.covered.resize(model.fields.size());
                auto paths = model_paths(node(op.declaration).body(), {initial}, model, op);
                auto relation = model_boolean(false, op.span);
                for (const auto& path : paths) {
                    if (op.returned && !path.returned) {
                        model_error(op.declaration,
                                    "describe the result with return, return where, or explicit "
                                    "outcome cases",
                                    "E0418");
                    }
                    for (uint32_t i = 0; i < path.covered.size(); ++i) {
                        if (!path.covered[i]) {
                            model_error(op.declaration,
                                        "operation '" + op.name + "' does not cover state field '" +
                                            model.fields[i].name +
                                            "'; assign, constrain, or preserve it",
                                        "E0418");
                        }
                    }
                    auto branch =
                        model_binary(TokenKind::AndAnd, path.guard,
                                     model_conjunction(path.predicates, op.span), op.span);
                    relation = model_binary(TokenKind::OrOr, relation, branch, op.span);
                }
                if (paths.size() == 1 &&
                    p_.expressions[paths[0].guard.value].kind == ExprKind::Boolean &&
                    p_.expressions[paths[0].guard.value].literal == "true") {
                    op.postconditions = paths[0].predicates;
                    op.updates = paths[0].updates;
                } else {
                    op.postconditions = {relation};
                }
                model_return(op.relation, model_binary(TokenKind::AndAnd,
                                                       model_conjunction(op.preconditions, op.span),
                                                       relation, op.span));
                // A separate proof establishes preservation; the relation itself never
                // assumes the final invariant, which would make this circular.
                auto preservation = model_function(model.name + "." + op.name + ".preserves",
                                                   op.declaration, void_type);
                auto& lemma = p_.functions[preservation.value];
                lemma.mode = Mode::Proof;
                lemma.generics = model.generics;
                lemma.parameters = p_.functions[op.relation.value].parameters;
                lemma.labels.resize(lemma.parameters.size(), "_");
                lemma.preconditions = op.preconditions;
                if (!invariants.empty()) {
                    lemma.preconditions.push_back(relation);
                }
                Expression final_valid;
                final_valid.kind = ExprKind::Call;
                final_valid.type = bool_type;
                final_valid.function = model.invariant;
                final_valid.arguments = {lookup("after")};
                final_valid.span = op.span;
                for (auto generic : model.generics) {
                    final_valid.type_arguments.push_back(
                        c_.semantics.types.parameter(generic).type);
                }
                lemma.postconditions.push_back(add(std::move(final_valid)));
                lemma.dependencies = {op.relation, model.invariant};
                Statement empty;
                empty.kind = StmtKind::Block;
                empty.span = op.span;
                lemma.body = add(std::move(empty));
            }
        } catch (InvalidSpecification&) {
        }
    }
    scopes_.clear();
    type_parameters_.clear();
    model_scope_.clear();
    for (size_t i = 1; i < c_.models->operations.size(); ++i) {
        const auto& op = c_.models->operations[i];
        for (auto dependency : p_.functions[op.relation.value].dependencies) {
            if (reaches(dependency.value, op.relation.value)) {
                c_.diagnostics.error("E0418", op.span,
                                     "model operation composition must be acyclic");
                break;
            }
        }
    }
}
sem::Substitution model_substitution_;
std::map<uint32_t, VariableId> model_quantifiers_;
ExprId model_substitute(ExprId id, const std::map<uint32_t, ExprId>& replacements,
                        std::map<uint32_t, ExprId>& memo, unsigned depth = 0) {
    if (depth > 256) {
        throw std::length_error("model substitution exceeds 256 levels");
    }
    if (auto found = memo.find(id.value); found != memo.end()) {
        return found->second;
    }
    auto e = p_.expressions.at(id.value);
    if (e.kind == ExprKind::Variable) {
        if (auto found = replacements.find(e.variable.value); found != replacements.end()) {
            return found->second;
        }
    }
    e.type = substitute(e.type, model_substitution_);
    if (e.variable && !model_substitution_.empty()) {
        auto [found, inserted] = model_quantifiers_.try_emplace(e.variable.value);
        if (inserted) {
            const auto source = p_.variables[e.variable.value];
            found->second = variable(source.name, substitute(source.type, model_substitution_),
                                     source.span, source.mutable_variable);
        }
        e.variable = found->second;
    }
    for (auto& type : e.type_arguments) {
        type = c_.semantics.types.substitute(type, model_substitution_);
    }
    for (auto& child : e.arguments) {
        child = model_substitute(child, replacements, memo, depth + 1);
    }
    if (e.kind == ExprKind::Field && !e.arguments.empty()) {
        const auto& base = p_.expressions[e.arguments[0].value];
        if (base.kind == ExprKind::Construct && e.index < base.arguments.size()) {
            memo.emplace(id.value, base.arguments[e.index]);
            return base.arguments[e.index];
        }
    }
    // Beta-reduce simple predicates to avoid quantified record wrappers. Scalar
    // relations retain calls so their equations keep dispatch certificates compact.
    if (e.kind == ExprKind::Call && !model_substitution_.empty() &&
        generated_models_.contains(e.function.value)) {
        const auto callee = p_.functions[e.function.value];
        if (callee.mode == Mode::Specification && callee.body && callee.preconditions.empty() &&
            std::all_of(callee.generics.begin(), callee.generics.end(), [&](auto generic) {
                return model_substitution_.contains(generic.value);
            })) {
            auto body = p_.statements[callee.body.value];
            if (body.kind == StmtKind::Block && body.children.size() == 1) {
                body = p_.statements[body.children[0].value];
            }
            if (body.kind == StmtKind::Return && body.expression &&
                !std::any_of(callee.dependencies.begin(), callee.dependencies.end(),
                             [&](auto dep) { return reaches(dep.value, e.function.value); })) {
                auto arguments = replacements;
                for (size_t i = 0; i < callee.parameters.size(); ++i) {
                    arguments[callee.parameters[i].value] = e.arguments.at(i);
                }
                std::map<uint32_t, ExprId> nested;
                auto result = model_substitute(body.expression, arguments, nested, depth + 1);
                memo.emplace(id.value, result);
                return result;
            }
        }
    }
    auto result = add(std::move(e));
    memo.emplace(id.value, result);
    if (auto found = p_.triggers.find(id.value); found != p_.triggers.end()) {
        auto trigger = found->second;
        for (auto& term : trigger.terms) {
            term = model_substitute(term, replacements, memo, depth + 1);
        }
        p_.triggers.emplace(result.value, std::move(trigger));
    }
    return result;
}
void model_executable_scope(FunctionId id) {
    function_ = id;
    scopes_ = {{}};
    type_parameters_.clear();
    postcondition_ = false;
    const auto& runtime = c_.semantics.functions[function().executable.value];
    for (auto parameter : runtime.generics) {
        const auto& generic = c_.semantics.types.parameter(parameter);
        if (!generic.size) {
            type_parameters_[generic.display_name] = generic.type;
        }
    }
    for (uint32_t i = 0; i < runtime.parameters.size(); ++i) {
        Expression e;
        e.kind = ExprKind::Local;
        e.type = native(runtime.parameters[i].type);
        e.index = i + 1;
        e.span = runtime.span;
        bind(runtime.parameters[i].name, add(std::move(e)), runtime.syntax);
    }
}
void collect_model_bindings() {
    for (auto declaration : c_.active_declarations()) {
        if (node(declaration).kind != NodeKind::SpecRefinement || !c_.ok()) {
            continue;
        }
        try {
            auto& models = *c_.models;
            auto found =
                models.names.find(qualified(spelling(node(declaration).annotation()), declaration));
            if (found == models.names.end()) {
                model_error(declaration, "unknown model in refinement", "E0417");
            }
            const auto model = models.models[found->second.value];
            visible(model.declaration, declaration);
            models.references[node(declaration).annotation().value] = model.declaration;
            Refinement refinement;
            refinement.name = qualified(name(node(declaration).name), declaration);
            refinement.span = node(declaration).span;
            refinement.declaration = declaration;
            refinement.model = found->second;
            if (p_.names.contains(refinement.name) || models.names.contains(refinement.name) ||
                c_.semantics.names.contains(refinement.name)) {
                model_error(declaration, "refinement name conflicts with another declaration",
                            "E0417");
            }
            NodeId projection;
            for (auto member : c_.ast.children(declaration)) {
                if (node(member).kind == NodeKind::ModelState) {
                    if (projection) {
                        model_error(member, "duplicate state projection", "E0417");
                    }
                    projection = member;
                }
            }
            if (!projection && !model.fields.empty()) {
                model_error(declaration, "a stateful refinement requires a state projection",
                            "E0417");
            }
            NodeId trace;
            for (auto binding : c_.ast.children(declaration)) {
                if (node(binding).kind == NodeKind::ModelTrace) {
                    if (trace) {
                        model_error(binding, "a refinement has at most one finite trace", "E0417");
                    }
                    trace = binding;
                    continue;
                }
                if (node(binding).kind == NodeKind::ModelState) {
                    continue;
                }
                if (node(binding).kind != NodeKind::ModelBinding) {
                    model_error(binding, "unsupported refinement member", "E0417");
                }
                auto target =
                    p_.names.find(qualified(spelling(node(binding).annotation()), binding));
                if (target == p_.names.end() || !p_.functions[target->second.value].executable) {
                    model_error(binding, "binding target must be an executable function", "E0417");
                }
                visible(p_.functions[target->second.value].declaration, binding);
                if (!bound_model_executables_.insert(target->second.value).second) {
                    model_error(
                        binding,
                        "an executable has one model binding; combine its guarantees in the model",
                        "E0417");
                }
                auto call = node(binding).body();
                if (node(call).kind != NodeKind::Call) {
                    model_error(call, "bind to an operation call", "E0417");
                }
                auto operation_name = spelling(node(call).callee());
                auto operation =
                    std::find_if(model.operations.begin(), model.operations.end(), [&](auto id) {
                        return models.operations[id.value].name == operation_name;
                    });
                if (operation == model.operations.end()) {
                    model_error(call, "unknown operation '" + operation_name + "'", "E0417");
                }
                auto op = models.operations[operation->value];
                models.references[node(binding).annotation().value] =
                    p_.functions[target->second.value].declaration;
                models.references[node(call).callee().value] = op.declaration;
                model_executable_scope(target->second);
                model_substitution_.clear();
                model_quantifiers_.clear();
                auto type_arguments = c_.ast.children(node(declaration).annotation());
                if (type_arguments.size() != model.generics.size()) {
                    model_error(declaration, "refinement model type argument count does not match",
                                "E0417");
                }
                for (size_t i = 0; i < type_arguments.size(); ++i) {
                    auto type = native_type(annotation(type_arguments[i]));
                    if (!type || type == sem::builtin(mir::Builtin::Void)) {
                        model_error(type_arguments[i], "model type arguments require value types",
                                    "E0417");
                    }
                    model_substitution_.emplace(model.generics[i].value, sem::Argument{type, {}});
                }
                auto result_type = substitute(op.result, model_substitution_);
                const auto& runtime = c_.semantics.functions[function().executable.value];
                if (std::count_if(runtime.parameters.begin(), runtime.parameters.end(),
                                  [](const auto& parameter) {
                                      return parameter.convention == mir::Convention::Inout;
                                  }) > 1) {
                    model_error(binding, "a model binding supports at most one mutable input root",
                                "E0417");
                }
                ModelBinding mapped;
                mapped.declaration = binding;
                mapped.span = node(binding).span;
                mapped.operation = *operation;
                mapped.executable = target->second;
                std::vector<ExprId> after(model.fields.size());
                if (projection) {
                    auto parameters = c_.ast.children(node(projection).generics);
                    if (parameters.size() != 1 || !node(binding).else_body()) {
                        model_error(binding, "bind a state root to a projection with one parameter",
                                    "E0417");
                    }
                    auto root = expression(node(binding).else_body());
                    auto type = annotation(node(parameters[0]).annotation());
                    expect(root, type, binding);
                    scopes_.emplace_back();
                    bind(name(node(parameters[0]).name), root, projection);
                    for (auto field : c_.ast.children(projection)) {
                        auto index = model_field_index(model, field);
                        if (after[index]) {
                            model_error(field, "duplicate projected state field", "E0417");
                        }
                        auto type = substitute(model.fields[index].type, model_substitution_);
                        after[index] = expression(node(field).initializer(), type);
                        expect(after[index], type, field);
                    }
                    scopes_.pop_back();
                }
                if (std::any_of(after.begin(), after.end(), [](auto value) { return !value; })) {
                    model_error(projection, "state projection must cover every model field",
                                "E0417");
                }
                Expression state;
                state.kind = ExprKind::Construct;
                state.type = substitute(model.state, model_substitution_);
                state.arguments = after;
                state.span = node(binding).span;
                auto current = add(state);
                Expression previous;
                previous.kind = ExprKind::Old;
                previous.type = state.type;
                previous.arguments = {current};
                previous.span = node(binding).span;
                auto old = add(previous);
                auto inputs = c_.ast.children(call);
                if (inputs.size() != op.parameters.size()) {
                    model_error(call, "operation input count does not match", "E0417");
                }
                std::map<uint32_t, ExprId> pre{{op.before.value, current}};
                std::map<uint32_t, ExprId> post{{op.before.value, old}, {op.after.value, current}};
                for (size_t i = 0; i < inputs.size(); ++i) {
                    auto type =
                        substitute(p_.variables[op.parameters[i].value].type, model_substitution_);
                    auto value = expression(node(inputs[i]).operand(), type);
                    expect(value, type, inputs[i]);
                    pre[op.parameters[i].value] = value;
                    Expression before = previous;
                    before.type = type;
                    before.arguments = {value};
                    post[op.parameters[i].value] = add(std::move(before));
                    mapped.arguments.push_back(value);
                }
                postcondition_ = true;
                std::vector<ExprId> footprint;
                for (auto clause : c_.ast.children(node(binding).contracts)) {
                    auto kind = name(node(clause).name);
                    if (kind == "returns") {
                        if (!op.returned || mapped.result) {
                            model_error(clause, "unexpected or duplicated result mapping", "E0417");
                        }
                        mapped.result = expression(c_.ast.children(clause).front(), result_type);
                        expect(mapped.result, result_type, clause);
                    } else if (kind == "modifies") {
                        for (auto field : c_.ast.children(clause)) {
                            auto value = expression(field);
                            auto root = value;
                            while (p_.expressions[root.value].kind == ExprKind::Field) {
                                root = p_.expressions[root.value].arguments.front();
                            }
                            const auto access = p_.expressions[root.value];
                            const auto& runtime =
                                c_.semantics.functions[function().executable.value];
                            if (access.kind != ExprKind::Local || !access.index ||
                                access.index > runtime.parameters.size() ||
                                runtime.parameters[access.index - 1].convention !=
                                    mir::Convention::Inout) {
                                model_error(field,
                                            "model footprints name an inout input root or field",
                                            "E0417");
                            }
                            footprint.push_back(value);
                        }
                    } else {
                        model_error(clause, "bindings accept only returns and modifies clauses",
                                    "E0417");
                    }
                }
                auto footprint_key = [&](ExprId id) {
                    std::string key;
                    while (p_.expressions[id.value].kind == ExprKind::Field) {
                        const auto& access = p_.expressions[id.value];
                        key = "." + std::to_string(access.index) + key;
                        id = access.arguments.front();
                    }
                    return std::to_string(p_.expressions[id.value].index) + key;
                };
                if (!footprint.empty() && !function().modifies.empty()) {
                    std::set<std::string> written, generated;
                    for (auto field : function().modifies) {
                        written.insert(footprint_key(field));
                    }
                    for (auto field : footprint) {
                        generated.insert(footprint_key(field));
                    }
                    if (written != generated) {
                        model_error(
                            binding,
                            "binding and implementation must declare the same concrete footprint",
                            "E0417");
                    }
                } else if (!footprint.empty()) {
                    function().modifies = std::move(footprint);
                }
                if (op.returned && !mapped.result) {
                    if (function().result != result_type) {
                        model_error(binding,
                                    "different result types require an explicit returns mapping",
                                    "E0417");
                    }
                    Expression result;
                    result.kind = ExprKind::Result;
                    result.type = result_type;
                    result.span = node(binding).span;
                    mapped.result = add(std::move(result));
                }
                if (!op.returned && function().result != void_type) {
                    model_error(binding, "model operation must describe the implementation result",
                                "E0417");
                }
                if (op.returned) {
                    post[op.returned.value] = mapped.result;
                }
                mapped.handwritten_postconditions = function().postconditions;
                std::map<uint32_t, ExprId> memo;
                auto handwritten = std::move(function().preconditions);
                function().preconditions.clear();
                for (auto clause : op.preconditions) {
                    function().preconditions.push_back(model_substitute(clause, pre, memo));
                }
                function().admissibility = std::move(handwritten);
                memo.clear();
                for (auto clause : op.postconditions) {
                    function().postconditions.push_back(model_substitute(clause, post, memo));
                }
                Expression invariant;
                invariant.kind = ExprKind::Call;
                invariant.type = bool_type;
                invariant.function = model.invariant;
                invariant.arguments = {current};
                invariant.span = node(binding).span;
                for (auto generic : model.generics) {
                    invariant.type_arguments.push_back(model_substitution_.at(generic.value).type);
                }
                if (model.invariant_syntax) {
                    function().postconditions.push_back(add(std::move(invariant)));
                }
                function().dependencies.push_back(op.relation);
                function().dependencies.push_back(
                    p_.names.at(model.name + "." + op.name + ".preserves"));
                for (auto dependency : p_.functions[op.relation.value].dependencies) {
                    function().dependencies.push_back(dependency);
                }
                mapped.after = std::move(after);
                refinement.bindings.push_back(std::move(mapped));
            }
            if (trace) {
                auto target = p_.names.find(qualified(spelling(node(trace).annotation()), trace));
                auto binding = std::find_if(
                    refinement.bindings.begin(), refinement.bindings.end(), [&](const auto& value) {
                        return target != p_.names.end() && value.executable == target->second;
                    });
                if (binding == refinement.bindings.end()) {
                    model_error(trace, "trace target must be bound in this refinement", "E0417");
                }
                const auto& op = models.operations[binding->operation.value];
                const auto& runtime =
                    c_.semantics
                        .functions[p_.functions[binding->executable.value].executable.value];
                if (!model.generics.empty() || model.invariant_syntax ||
                    !op.preconditions.empty() || op.result != void_type ||
                    runtime.parameters.size() != 2 ||
                    runtime.parameters[0].convention != mir::Convention::Inout ||
                    runtime.parameters[1].convention == mir::Convention::Inout ||
                    binding->arguments.size() != 1) {
                    model_error(trace,
                                "finite traces require a total nongeneric operation with a state "
                                "root and one event input",
                                "E0417");
                }
                const auto& event = p_.expressions[binding->arguments[0].value];
                if (event.kind != ExprKind::Local || event.index != 2) {
                    model_error(trace, "finite trace event mapping must be the event input",
                                "E0417");
                }
                std::function<bool(ExprId)> state_only = [&](ExprId id) {
                    const auto& value = p_.expressions[id.value];
                    if (value.kind == ExprKind::Local && value.index != 1) {
                        return false;
                    }
                    return std::all_of(value.arguments.begin(), value.arguments.end(), state_only);
                };
                if (!std::all_of(binding->after.begin(), binding->after.end(), state_only)) {
                    model_error(trace,
                                "finite trace state projection must depend only on the state root",
                                "E0417");
                }
                refinement.trace = binding->executable;
                models.references[node(trace).annotation().value] =
                    p_.functions[binding->executable.value].declaration;
            }
            auto id = RefinementId{static_cast<uint32_t>(models.refinements.size())};
            if (refinement.bindings.empty()) {
                model_error(declaration, "a refinement requires at least one operation binding",
                            "E0417");
            }
            if (!models.refinement_names.emplace(refinement.name, id).second) {
                model_error(declaration, "duplicate refinement name", "E0417");
            }
            models.refinements.push_back(std::move(refinement));
        } catch (InvalidSpecification&) {
        }
    }
    scopes_.clear();
    postcondition_ = false;
    type_parameters_.clear();
}
