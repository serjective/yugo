// Partial projections require the definedness obligations from ordinary verification.
struct ModelContext {
    std::map<uint32_t, std::string> locals, before, variables;
    std::string result;
};
std::string model_type(TypeId id) {
    const auto& value = c_.proofs.types.at(id.value);
    switch (value.kind) {
    case TypeKind::Void:
        return "Unit";
    case TypeKind::Bool:
        return "Bool";
    case TypeKind::MathInt:
        return "Int";
    case TypeKind::Native:
        return type(value.native);
    case TypeKind::Record: {
        if (auto found = logical_types_.find(id.value); found != logical_types_.end()) {
            return found->second;
        }
        const auto& record = c_.proofs.records.at(value.aggregate);
        auto name = fresh_name(record.name);
        logical_types_[id.value] = name;
        std::string text = "structure " + name + " where\n";
        for (const auto& field : record.fields) {
            text += "  " + identifier(field.name) + " : " + model_type(field.type) + "\n";
        }
        types_text_.push_back(text + "  deriving Inhabited, DecidableEq, Repr\n");
        return name;
    }
    default:
        throw Unsupported(
            "logical sequences and abstract types have no direct Lean refinement translation yet");
    }
}
std::string model_field_name(TypeId id, uint32_t index) {
    const auto& value = c_.proofs.types.at(id.value);
    if (value.kind == TypeKind::Record) {
        return identifier(c_.proofs.records.at(value.aggregate).fields.at(index).name);
    }
    if (value.kind == TypeKind::Native) {
        return field_name(types().record(value.native).fields.at(index), index);
    }
    throw Unsupported("model field has no translated aggregate type");
}
std::string model_number(const std::string& value, TypeId id) {
    const auto& metadata = c_.proofs.types.at(id.value);
    if (metadata.kind == TypeKind::MathInt) {
        return value;
    }
    if (metadata.kind == TypeKind::Native && is_integer(metadata.native)) {
        return "(BitVec.ofInt " + std::to_string(bits(metadata.native)) + " " + value + ")";
    }
    throw Unsupported("noninteger logical literal");
}
std::string model_math(const std::string& value, TypeId id) {
    const auto& metadata = c_.proofs.types.at(id.value);
    if (metadata.kind == TypeKind::MathInt) {
        return value;
    }
    if (metadata.kind == TypeKind::Native && is_integer(metadata.native)) {
        return is_signed(metadata.native) ? "(" + value + ").toInt"
                                          : "((" + value + ").toNat : Int)";
    }
    throw Unsupported("noninteger logical conversion");
}
std::string model_expression(ExprId id, const ModelContext& context, unsigned depth = 0) {
    if (++model_terms_ > 200000 || depth > 256) {
        throw std::length_error("model Lean translation exceeds expression budget");
    }
    const auto& e = c_.proofs.expressions.at(id.value);
    auto argument = [&](size_t i) {
        return model_expression(e.arguments.at(i), context, depth + 1);
    };
    auto argument_type = [&](size_t i) {
        return c_.proofs.expressions.at(e.arguments.at(i).value).type;
    };
    switch (e.kind) {
    case ExprKind::Integer:
        return model_number(e.literal, e.type);
    case ExprKind::Boolean:
        return e.literal;
    case ExprKind::Variable:
        return context.variables.at(e.variable.value);
    case ExprKind::Local:
        return context.locals.at(e.index);
    case ExprKind::Result:
        if (context.result.empty()) {
            throw Unsupported("result outside a model result projection");
        }
        return context.result;
    case ExprKind::Old: {
        auto entry = context;
        entry.locals = context.before;
        return model_expression(e.arguments.at(0), entry, depth + 1);
    }
    case ExprKind::Field:
        return "(" + argument(0) + ")." + model_field_name(argument_type(0), e.index);
    case ExprKind::Construct: {
        std::string text = "(" + model_type(e.type) + ".mk";
        for (size_t i = 0; i < e.arguments.size(); ++i) {
            text += " " + argument(i);
        }
        return text + ")";
    }
    case ExprKind::Variant: {
        const auto& enumeration = types().enumeration(c_.proofs.types.at(e.type.value).native);
        std::string text =
            "(" + model_type(e.type) + "." + identifier(enumeration.variants.at(e.index).name);
        for (size_t i = 0; i < e.arguments.size(); ++i) {
            text += " " + argument(i);
        }
        return text + ")";
    }
    case ExprKind::IsVariant:
    case ExprKind::Payload: {
        const auto& base = c_.proofs.types.at(argument_type(0).value);
        const auto& enumeration = types().enumeration(base.native);
        const auto& variant = enumeration.variants.at(e.index);
        const auto& fields = types().record(variant.payload).fields;
        std::string pattern = "." + identifier(variant.name);
        std::string payload = "(" + model_type(e.type) + ".mk";
        for (size_t i = 0; i < fields.size(); ++i) {
            pattern += " q" + std::to_string(i);
            payload += " q" + std::to_string(i);
        }
        payload += ")";
        return "(match " + argument(0) + " with | " + pattern + " => " +
               (e.kind == ExprKind::IsVariant ? "true" : payload) + " | _ => " +
               (e.kind == ExprKind::IsVariant ? "false" : "default") + ")";
    }
    case ExprKind::Cast: {
        const auto& source = c_.proofs.types.at(argument_type(0).value);
        const auto& target = c_.proofs.types.at(e.type.value);
        if (source.native && target.native && is_integer(source.native) &&
            is_integer(target.native) && !is_signed(source.native)) {
            return "(BitVec.setWidth " + std::to_string(bits(target.native)) + " " + argument(0) +
                   ")";
        }
        auto value = model_math(argument(0), argument_type(0));
        return c_.proofs.types.at(e.type.value).kind == TypeKind::MathInt
                   ? value
                   : model_number(value, e.type);
    }
    case ExprKind::Conditional:
        return "(if " + argument(0) + " = true then " + argument(1) + " else " + argument(2) + ")";
    case ExprKind::Unary: {
        std::string operation = e.op == TokenKind::Bang    ? "!"
                                : e.op == TokenKind::Minus ? "-"
                                : e.op == TokenKind::Tilde ? "~~~"
                                                           : "+";
        return "(" + operation + argument(0) + ")";
    }
    case ExprKind::Binary: {
        auto a = argument(0), b = argument(1);
        auto value_type = argument_type(0);
        const auto& metadata = c_.proofs.types.at(value_type.value);
        std::string operation;
        using enum TokenKind;
        switch (e.op) {
        case EqualEqual:
            return "(decide (" + a + " = " + b + "))";
        case BangEqual:
            return "(decide (" + a + " ≠ " + b + "))";
        case AndAnd:
            operation = "&&";
            break;
        case OrOr:
            operation = "||";
            break;
        case Implies:
            return "(!" + a + " || " + b + ")";
        case Less:
        case LessEqual:
        case Greater:
        case GreaterEqual:
            operation = e.op == Less ? "<" : e.op == LessEqual ? "≤" : e.op == Greater ? ">" : "≥";
            return "(decide (" + model_math(a, value_type) + " " + operation + " " +
                   model_math(b, value_type) + "))";
        case Plus:
        case WrapAdd:
            operation = "+";
            break;
        case Minus:
        case WrapSub:
            operation = "-";
            break;
        case Star:
        case WrapMul:
            operation = "*";
            break;
        case Slash:
        case Percent:
            if (metadata.kind == TypeKind::MathInt ||
                (metadata.native && is_signed(metadata.native))) {
                auto value = "(Int." + std::string(e.op == Slash ? "tdiv" : "tmod") + " " +
                             model_math(a, value_type) + " " + model_math(b, value_type) + ")";
                return metadata.kind == TypeKind::MathInt ? value : model_number(value, value_type);
            }
            operation = e.op == Slash ? "/" : "%";
            break;
        case Amp:
            operation = "&&&";
            break;
        case Pipe:
            operation = "|||";
            break;
        case Caret:
            operation = "^^^";
            break;
        case ShiftLeft:
        case ShiftRight:
            if (metadata.native && is_signed(metadata.native) && e.op == ShiftRight) {
                return "(BitVec.sshiftRight " + a + " (" + b + ").toNat)";
            }
            operation = e.op == ShiftLeft ? "<<<" : ">>>";
            b = "(" + b + ").toNat";
            break;
        default:
            throw lean::Unsupported("model binary operation has no direct translation");
        }
        return "(" + a + " " + operation + " " + b + ")";
    }
    case ExprKind::Call: {
        auto name = model_function(e.function);
        std::string text = "(" + name;
        for (size_t i = 0; i < e.arguments.size(); ++i) {
            text += " " + argument(i);
        }
        return text + ")";
    }
    default:
        throw Unsupported("model expression has no direct Lean translation yet");
    }
}
std::string model_statement(StmtId id, const ModelContext& context, std::string rest,
                            unsigned depth = 0) {
    if (depth > 256) {
        throw std::length_error("logical statement translation exceeds 256 levels");
    }
    const auto& s = c_.proofs.statements.at(id.value);
    switch (s.kind) {
    case StmtKind::Return:
        return model_expression(s.expression, context);
    case StmtKind::Block:
        for (auto i = s.children.rbegin(); i != s.children.rend(); ++i) {
            rest = model_statement(*i, context, std::move(rest), depth + 1);
        }
        return rest;
    case StmtKind::If: {
        auto yes = model_statement(s.children.at(0), context, rest, depth + 1);
        auto no =
            s.children.size() > 1 ? model_statement(s.children[1], context, rest, depth + 1) : rest;
        return "(if " + model_expression(s.expression, context) + " then " + yes + " else " + no +
               ")";
    }
    case StmtKind::Let:
        return "(let " + context.variables.at(s.variable.value) +
               " := " + model_expression(s.expression, context) + "; " + rest + ")";
    default:
        throw Unsupported("logical loops or proof statements have no direct Lean translation yet");
    }
}
std::string model_function(FunctionId id) {
    if (auto found = logical_functions_.find(id.value); found != logical_functions_.end()) {
        return found->second;
    }
    const auto& f = c_.proofs.functions.at(id.value);
    if (f.mode != Mode::Specification || !f.generics.empty() ||
        !active_logical_.insert(id.value).second) {
        throw Unsupported(
            "generic, recursive or proof functions have no direct model translation yet");
    }
    auto name = "YugoModel." + f.name;
    ModelContext context;
    std::string signature;
    for (auto variable : f.parameters) {
        const auto& v = c_.proofs.variables.at(variable.value);
        auto local = "v" + std::to_string(variable.value);
        context.variables[variable.value] = local;
        signature += " (" + local + " : " + model_type(v.type) + ")";
    }
    // Local variable IDs are global in the proof IR and therefore capture-free.
    for (uint32_t i = 1; i < c_.proofs.variables.size(); ++i) {
        context.variables.try_emplace(i, "v" + std::to_string(i));
    }
    auto result_type = model_type(f.result);
    auto body = model_statement(f.body, context, "default");
    models_text_ += "def " + name + signature + " : " + result_type + " :=\n  " + body + "\n\n";
    logical_functions_[id.value] = name;
    logical_definitions_.push_back(name);
    active_logical_.erase(id.value);
    return name;
}
void model_refinement(const std::string& name, Translated& result) {
    if (!c_.models || !c_.models->refinement_names.contains(name)) {
        throw Unsupported("unknown DSL refinement '" + name + "'");
    }
    const auto& refinement = c_.models->refinements.at(c_.models->refinement_names.at(name).value);
    for (const auto& binding : refinement.bindings) {
        const auto& executable = c_.proofs.functions.at(binding.executable.value);
        const auto& native = c_.semantics.functions.at(executable.executable.value);
        const auto& op = c_.models->operations.at(binding.operation.value);
        const auto& model = c_.models->models.at(op.model.value);
        auto implementation = function(cfg::FunctionId{executable.executable.value});
        ModelContext context;
        std::string signature, inputs, introduced;
        unsigned outputs = native.result == sem::builtin(mir::Builtin::Void) ? 0 : 1;
        for (const auto& parameter : native.parameters) {
            outputs += parameter.convention == cfg::Convention::Inout;
        }
        auto output = [&](unsigned index) {
            std::string value = "final";
            if (outputs > 1) {
                for (unsigned i = 0; i < index; ++i) {
                    value += ".2";
                }
                if (index + 1 < outputs) {
                    value += ".1";
                }
            }
            return value;
        };
        unsigned written = 0;
        if (native.result != sem::builtin(mir::Builtin::Void)) {
            context.result = output(written++);
        }
        for (uint32_t i = 0; i < native.parameters.size(); ++i) {
            const auto& parameter = native.parameters[i];
            auto local = "p" + std::to_string(i);
            signature += " (" + local + " : " + type(parameter.type) + ")";
            inputs += " " + local;
            introduced += " " + local;
            context.before[i + 1] = local;
            context.locals[i + 1] =
                parameter.convention == cfg::Convention::Inout ? output(written++) : local;
        }
        auto entry = context;
        entry.locals = context.before;
        std::string pre = "True";
        for (auto clause : executable.preconditions) {
            pre += " ∧ (" + model_expression(clause, entry) + " = true)";
        }
        // The goal includes every generated and handwritten postcondition. The entire
        // relation is asserted on successful return; a trap cannot satisfy this claim.
        auto relation = model_function(op.relation);
        auto state = [&](const ModelContext& environment) {
            std::string value = "(" + model_type(model.state) + ".mk";
            for (auto field : binding.after) {
                value += " " + model_expression(field, environment);
            }
            return value + ")";
        };
        std::string post = "(" + relation + " " + state(entry) + " " + state(context);
        for (auto input : binding.arguments) {
            post += " " + model_expression(input, entry);
        }
        if (binding.result) {
            post += " " + model_expression(binding.result, context);
        }
        post += " = true)";
        for (auto clause : binding.handwritten_postconditions) {
            post += " ∧ (" + model_expression(clause, context) + " = true)";
        }
        if (model.invariant_syntax) {
            post += " ∧ (" + model_function(model.invariant) + " " + state(context) + " = true)";
        }
        auto goal = "YugoModel." + name + "." + std::string(c_.atoms.get(native.name)) + ".Goal";
        models_text_ += "def " + goal + " : Prop :=\n  " +
                        (signature.empty() ? "" : "∀" + signature + ", ") + "(" + pre +
                        ") →\n  match " + implementation + inputs + " with\n" +
                        "  | .error _ => False\n  | .ok final => " + post + "\n\n";
        Translated::Refinement claim;
        claim.report.name = name;
        claim.report.executable = executable.name;
        claim.report.model = model.name;
        claim.report.operation = op.name;
        claim.report.goal = "YugoExport." + goal;
        claim.report.certificate.kind = "direct-refinement";
        claim.theorem =
            "YugoRefinement." + name + "." + std::string(c_.atoms.get(native.name)) + ".refines";
        std::string definitions = goal;
        for (const auto& definition : logical_definitions_) {
            definitions += ", " + definition;
        }
        for (auto id : order_) {
            definitions += ", " + names_.at(id);
        }
        claim.proof = "import YugoExport\nopen YugoExport Yugo\n";
        claim.proof += "set_option linter.unusedSimpArgs false\n";
        claim.proof += "set_option maxRecDepth 16384\n";
        claim.proof += "theorem " + claim.theorem + " : " + claim.report.goal + " := by\n";
        claim.proof += "  unfold " + goal + "\n  intro" + introduced + " domain\n";
        unsigned split_count = 1, split_name = 0;
        std::function<void(sem::TypeId, std::string, unsigned)> split =
            [&](sem::TypeId value, std::string term, unsigned depth) {
                if (depth > 16) {
                    throw Unsupported("model refinement case analysis exceeds 16 type levels");
                }
                auto kind = types()[value].kind;
                if (is_bool(value)) {
                    split_count *= 2;
                    claim.proof += "  all_goals cases branch" + std::to_string(split_name++) +
                                   " : " + term + "\n";
                } else if (kind == sem::TypeKind::Enum) {
                    split_count *= types().enumeration(value).variants.size();
                    claim.proof += "  all_goals cases " + term + "\n";
                } else if (kind == sem::TypeKind::Record || kind == sem::TypeKind::Tuple) {
                    const auto& fields = types().record(value).fields;
                    for (size_t i = 0; i < fields.size(); ++i) {
                        split(fields[i].type, term + "." + field_name(fields[i], i), depth + 1);
                    }
                }
                if (split_count > 256) {
                    throw Unsupported("model refinement automation exceeds 256 input cases");
                }
            };
        for (uint32_t i = 0; i < native.parameters.size(); ++i) {
            split(native.parameters[i].type, "p" + std::to_string(i), 0);
        }
        claim.proof += "  all_goals simp (disch := first | decide | yugo_side) only [*, "
                       "Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, "
                       "Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, "
                       "Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, "
                       "true_and, and_true, false_and, and_false, true_or, or_true, "
                       "false_or, or_false, BitVec.ofInt_ofNat, ↓reduceIte, " +
                       definitions + ", yugo_exec] at *\n";
        claim.proof += "  all_goals try simp (disch := omega) only [Int.tmod_eq_emod_of_nonneg, "
                       "Int.natCast_emod, Int.natCast_add, Nat.mod_mod] at *\n";
        claim.proof += "  all_goals yugo_fields\n";
        result.refinements.push_back(std::move(claim));
        if (refinement.trace == binding.executable) {
            // The finite-list theorem composes the exact generated single-step claim.
            // It says nothing about a native driver loop or unbounded/liveness behavior.
            auto prefix = "YugoModel." + name + ".Trace";
            auto project = prefix + ".project";
            auto run = prefix + ".run";
            auto steps = prefix + ".steps";
            auto trace_goal = prefix + ".Goal";
            auto state_type = type(native.parameters.at(0).type);
            auto event_type = type(native.parameters.at(1).type);
            ModelContext projection;
            projection.locals[1] = "p0";
            models_text_ += "def " + project + " (p0 : " + state_type +
                            ") : " + model_type(model.state) + " := " + state(projection) + "\n\n";
            models_text_ += "def " + run + " (c : " + state_type + ") : List " + event_type +
                            " → Except Yugo.Trap " + state_type + "\n" +
                            "  | [] => .ok c\n  | i :: rest => do " + run + " (← " +
                            implementation + " c i) rest\n\n";
            models_text_ += "def " + steps + " (before : " + model_type(model.state) + ") : List " +
                            event_type + " → " + model_type(model.state) + " → Prop\n" +
                            "  | [], after => before = after\n" +
                            "  | i :: rest, after => ∃ next, " + relation +
                            " before next i = true ∧ " + steps + " next rest after\n\n";
            models_text_ += "def " + trace_goal + " : Prop :=\n  ∀ (c : " + state_type +
                            ") (program : List " + event_type + "), match " + run +
                            " c program with\n" + "  | .error _ => False\n  | .ok final => " +
                            steps + " (" + project + " c) program (" + project + " final)\n\n";
            const auto& single = result.refinements.back();
            Translated::Refinement trace;
            trace.report = single.report;
            trace.report.goal = "YugoExport." + trace_goal;
            trace.report.certificate.kind = "finite-trace";
            trace.theorem = "YugoRefinement." + name + ".trace_refines";
            trace.proof =
                single.proof + "\ntheorem " + trace.theorem + " : " + trace.report.goal +
                " := by\n  intro c program\n" + "  induction program generalizing c with\n" +
                "  | nil => rfl\n  | cons i rest ih =>\n" + "    have h := " + single.theorem +
                " c i (by simp)\n" + "    change (match " + implementation +
                " c i with | .error _ => False | .ok final => _) at h\n" +
                "    cases hs : " + implementation + " c i with\n" +
                "    | error e => simp only [hs] at h\n" + "    | ok next =>\n" +
                "      simp only [hs] at h\n" + "      simp only [" + run +
                ", hs, Yugo.ok_bind]\n" + "      have tail := ih next\n" +
                "      cases ht : " + run + " next rest with\n" +
                "      | error e => simp only [ht] at tail\n" + "      | ok final =>\n" +
                "        simp only [ht] at tail ⊢\n" + "        exact ⟨" + project + " next, " +
                (binding.handwritten_postconditions.empty() && !model.invariant_syntax ? "h"
                                                                                       : "h.1") +
                ", tail⟩\n";
            result.refinements.push_back(std::move(trace));
        }
    }
}
