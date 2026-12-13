#include "yugo/proof.h"
#include <algorithm>
#include <functional>
#include <set>

namespace yugo::proof {
TypeId Program::type(Type value) {
    auto found = std::find(types.begin(), types.end(), value);
    if (found != types.end()) {
        return {static_cast<uint32_t>(found - types.begin())};
    }
    TypeId result{static_cast<uint32_t>(types.size())};
    types.push_back(value);
    return result;
}
TypeId Program::record(std::string name, std::vector<LogicalField> fields) {
    for (uint32_t i = 0; i < records.size(); ++i) {
        if (records[i].name == name && records[i].fields == fields) {
            return type({TypeKind::Record, {}, {}, i});
        }
    }
    if (records.size() >= 65536 || fields.size() > 4096) {
        throw std::length_error("logical record budget exceeded");
    }
    auto index = static_cast<uint32_t>(records.size());
    records.push_back({std::move(name), std::move(fields)});
    return type({TypeKind::Record, {}, {}, index});
}
TypeId Program::enumeration(std::string name, std::vector<LogicalVariant> variants) {
    for (uint32_t i = 0; i < enumerations.size(); ++i) {
        if (enumerations[i].name == name && enumerations[i].variants == variants) {
            return type({TypeKind::Enum, {}, {}, i});
        }
    }
    if (enumerations.size() >= 65536 || variants.empty() || variants.size() > 4096) {
        throw std::length_error("logical enum budget exceeded");
    }
    auto index = static_cast<uint32_t>(enumerations.size());
    enumerations.push_back({std::move(name), std::move(variants)});
    return type({TypeKind::Enum, {}, {}, index});
}
bool validate(const Program& program, sem::Types& types, Diagnostics& diagnostics) {
    auto invalid = [&](SourceSpan span) {
        diagnostics.error("E0901", span, "malformed logical IR");
        return false;
    };
    auto valid_type = [&](TypeId type) { return type && type.value < program.types.size(); };
    std::function<bool(TypeId, TypeId, const sem::Substitution&)> instance;
    instance = [&](TypeId callee, TypeId caller, const sem::Substitution& bindings) {
        if (bindings.empty()) {
            return callee == caller;
        }
        const auto& a = program.types[callee.value];
        const auto& b = program.types[caller.value];
        if (a.kind == TypeKind::Sequence) {
            return b.kind == TypeKind::Sequence && instance(a.element, b.element, bindings);
        }
        if (a.kind == TypeKind::Enum && b.kind == TypeKind::Enum) {
            const auto& x = program.enumerations.at(a.aggregate);
            const auto& y = program.enumerations.at(b.aggregate);
            if (x.name != y.name || x.variants.size() != y.variants.size()) {
                return false;
            }
            for (size_t i = 0; i < x.variants.size(); ++i) {
                if (x.variants[i].name != y.variants[i].name ||
                    !instance(x.variants[i].payload, y.variants[i].payload, bindings)) {
                    return false;
                }
            }
            return true;
        }
        if (a.kind == TypeKind::Record && b.kind == TypeKind::Record) {
            const auto& x = program.records.at(a.aggregate);
            const auto& y = program.records.at(b.aggregate);
            if (x.name != y.name || x.fields.size() != y.fields.size()) {
                return false;
            }
            for (size_t i = 0; i < x.fields.size(); ++i) {
                if (x.fields[i].name != y.fields[i].name ||
                    !instance(x.fields[i].type, y.fields[i].type, bindings)) {
                    return false;
                }
            }
            return true;
        }
        if (a.kind != TypeKind::Native) {
            return callee == caller;
        }
        auto native = b.kind == TypeKind::Native ? b.native
                      : caller == bool_type      ? sem::builtin(mir::Builtin::Bool)
                                                 : sem::TypeId{};
        return native && types.substitute(a.native, bindings) == native;
    };
    if (program.types.size() < 4 || program.types[1].kind != TypeKind::Void ||
        program.types[2].kind != TypeKind::Bool || program.types[3].kind != TypeKind::MathInt ||
        program.expressions.empty() || program.statements.empty() || program.variables.empty() ||
        program.functions.empty()) {
        return invalid({});
    }
    for (uint32_t i = 1; i < program.types.size(); ++i) {
        const auto& t = program.types[i];
        switch (t.kind) {
        case TypeKind::Enum: {
            if (t.native || t.element || t.aggregate >= program.enumerations.size()) {
                return invalid({});
            }
            const auto& variants = program.enumerations[t.aggregate].variants;
            std::set<std::string> names;
            if (variants.empty()) {
                return invalid({});
            }
            for (const auto& variant : variants) {
                if (!variant.payload || variant.payload.value >= i || variant.name.empty() ||
                    !names.insert(variant.name).second ||
                    program.types[variant.payload.value].kind != TypeKind::Record) {
                    return invalid({});
                }
            }
            break;
        }
        case TypeKind::Record: {
            if (t.native || t.element || t.aggregate >= program.records.size()) {
                return invalid({});
            }
            std::set<std::string> names;
            for (const auto& field : program.records[t.aggregate].fields) {
                if (!field.type || field.type.value >= i || field.type == void_type ||
                    field.name.empty() || !names.insert(field.name).second) {
                    return invalid({});
                }
            }
            break;
        }
        case TypeKind::Void:
        case TypeKind::Bool:
        case TypeKind::MathInt:
            if (t.native || t.element) {
                return invalid({});
            }
            break;
        case TypeKind::Native:
            if (!t.native || t.element) {
                return invalid({});
            }
            break;
        case TypeKind::Sequence:
            if (t.native || !t.element || t.element.value >= i || t.element == void_type) {
                return invalid({});
            }
            break;
        default:
            return invalid({});
        }
    }
    for (uint32_t i = 1; i < program.variables.size(); ++i) {
        if (!valid_type(program.variables[i].type) || program.variables[i].type == void_type) {
            return invalid(program.variables[i].span);
        }
    }
    for (uint32_t i = 1; i < program.expressions.size(); ++i) {
        const auto& e = program.expressions[i];
        if (!valid_type(e.type)) {
            return invalid(e.span);
        }
        for (auto arg : e.arguments) {
            if (!arg || arg.value >= i) {
                return invalid(e.span);
            }
        }
        if ((e.kind == ExprKind::Variable || e.kind == ExprKind::Forall ||
             e.kind == ExprKind::Exists) &&
            (!e.variable || e.variable.value >= program.variables.size())) {
            return invalid(e.span);
        }
        if (e.kind == ExprKind::Call &&
            (!e.function || e.function.value >= program.functions.size())) {
            return invalid(e.span);
        }
        size_t arity = 0;
        switch (e.kind) {
        case ExprKind::Integer:
            if (e.literal.empty() || e.literal.size() > 4096 ||
                e.literal.find_first_not_of("0123456789") != std::string::npos) {
                return invalid(e.span);
            }
            break;
        case ExprKind::Boolean:
            if (e.type != bool_type || (e.literal != "true" && e.literal != "false")) {
                return invalid(e.span);
            }
            break;
        case ExprKind::Variable:
            if (e.type != program.variables[e.variable.value].type) {
                return invalid(e.span);
            }
            break;
        case ExprKind::Local:
        case ExprKind::Size:
            if (!e.index) {
                return invalid(e.span);
            }
            break;
        case ExprKind::Result:
            break;
        case ExprKind::Bytes:
            if (program.types[e.type.value].kind != TypeKind::Sequence ||
                e.literal.size() > 65536) {
                return invalid(e.span);
            }
            break;
        case ExprKind::Forall:
        case ExprKind::Exists:
            if (e.type != bool_type || e.arguments.size() != 1 ||
                program.expressions[e.arguments[0].value].type != bool_type) {
                return invalid(e.span);
            }
            arity = 1;
            break;
        case ExprKind::Cast:
            if (e.index > 1 ||
                (e.index == 1 && program.types[e.type.value].kind != TypeKind::Native)) {
                return invalid(e.span);
            }
            arity = 1;
            break;
        case ExprKind::Unary:
        case ExprKind::Old:
        case ExprKind::Snapshot:
        case ExprKind::Field:
        case ExprKind::Count:
        case ExprKind::IsVariant:
        case ExprKind::Payload:
        case ExprKind::Pointee:
        case ExprKind::Capacity:
            arity = 1;
            break;
        case ExprKind::RawMemory: {
            auto kind = static_cast<RawPredicate>(e.index);
            arity = kind == RawPredicate::Live       ? 1
                    : kind == RawPredicate::Aligned  ? 2
                    : kind == RawPredicate::Disjoint ? 4
                                                     : 3;
            if (kind > RawPredicate::Live ||
                (kind == RawPredicate::Bytes
                     ? program.types[e.type.value].kind != TypeKind::Sequence ||
                           program.types[program.types[e.type.value].element.value].native !=
                               sem::builtin(mir::Builtin::U8)
                     : e.type != bool_type)) {
                return invalid(e.span);
            }
            for (size_t i = 0; i < e.arguments.size(); ++i) {
                auto t = program.expressions[e.arguments[i].value].type;
                auto native = program.types[t.value].native;
                if (i == 0 || (kind == RawPredicate::Derived && i == 1) ||
                    (kind == RawPredicate::Disjoint && i == 2)) {
                    if (!native || types[native].kind != sem::TypeKind::Pointer ||
                        (kind == RawPredicate::Writable && !types.pointer(native).writable)) {
                        return invalid(e.span);
                    }
                } else if (t != math_type && (!native || !types.integer(native))) {
                    return invalid(e.span);
                }
            }
            break;
        }
        case ExprKind::RegionRemaining:
            if (program.types[e.type.value].native != sem::builtin(mir::Builtin::I64)) {
                return invalid(e.span);
            }
            arity = 1;
            break;
        case ExprKind::Callable:
            if (e.type != bool_type || e.arguments.empty() || e.index > 1) {
                return invalid(e.span);
            }
            arity = e.arguments.size();
            break;
        case ExprKind::Sequence: {
            static constexpr size_t operands[] = {2, 3, 1, 1, 3};
            if (e.index >= std::size(operands) || e.arguments.size() != operands[e.index] ||
                program.types[e.type.value].kind != TypeKind::Sequence ||
                program.expressions[e.arguments[0].value].type != e.type) {
                return invalid(e.span);
            }
            arity = operands[e.index];
            break;
        }
        case ExprKind::Binary:
        case ExprKind::Index:
            arity = 2;
            break;
        case ExprKind::Conditional:
            if (e.arguments.size() != 3 ||
                program.expressions[e.arguments[0].value].type != bool_type ||
                program.expressions[e.arguments[1].value].type != e.type ||
                program.expressions[e.arguments[2].value].type != e.type) {
                return invalid(e.span);
            }
            arity = 3;
            break;
        case ExprKind::Call: {
            const auto& target = program.functions[e.function.value];
            if (target.mode == Mode::Executable ||
                e.type_arguments.size() != target.generics.size()) {
                return invalid(e.span);
            }
            sem::Substitution bindings;
            for (size_t j = 0; j < target.generics.size(); ++j) {
                if (!types.valid(e.type_arguments[j]) ||
                    types[e.type_arguments[j]].kind == sem::TypeKind::Void) {
                    return invalid(e.span);
                }
                bindings[target.generics[j].value] = {e.type_arguments[j], {}};
            }
            if (!valid_type(target.result) || !instance(target.result, e.type, bindings)) {
                return invalid(e.span);
            }
            arity = target.parameters.size();
            if (e.arguments.size() != arity) {
                return invalid(e.span);
            }
            for (size_t j = 0; j < arity; ++j) {
                if (!target.parameters[j] ||
                    target.parameters[j].value >= program.variables.size() ||
                    !instance(program.variables[target.parameters[j].value].type,
                              program.expressions[e.arguments[j].value].type, bindings)) {
                    return invalid(e.span);
                }
            }
            break;
        }
        case ExprKind::Construct:
        case ExprKind::Variant:
            arity = e.arguments.size();
            break;
        default:
            return invalid(e.span);
        }
        if (e.arguments.size() != arity) {
            return invalid(e.span);
        }
        if (e.kind == ExprKind::Variant && program.types[e.type.value].kind == TypeKind::Enum) {
            const auto& variants =
                program.enumerations[program.types[e.type.value].aggregate].variants;
            if (e.index >= variants.size()) {
                return invalid(e.span);
            }
            auto payload = variants[e.index].payload;
            const auto& fields = program.records[program.types[payload.value].aggregate].fields;
            if (fields.size() != e.arguments.size()) {
                return invalid(e.span);
            }
            for (size_t i = 0; i < fields.size(); ++i) {
                if (fields[i].type != program.expressions[e.arguments[i].value].type) {
                    return invalid(e.span);
                }
            }
        }
        if ((e.kind == ExprKind::Payload || e.kind == ExprKind::IsVariant) &&
            program.types[program.expressions[e.arguments[0].value].type.value].kind ==
                TypeKind::Enum) {
            auto type = program.expressions[e.arguments[0].value].type;
            const auto& variants =
                program.enumerations[program.types[type.value].aggregate].variants;
            if (e.index >= variants.size() ||
                e.type != (e.kind == ExprKind::IsVariant ? bool_type : variants[e.index].payload)) {
                return invalid(e.span);
            }
        }
        if (e.kind == ExprKind::Construct && program.types[e.type.value].kind == TypeKind::Record) {
            const auto& fields = program.records[program.types[e.type.value].aggregate].fields;
            if (e.index || fields.size() != e.arguments.size()) {
                return invalid(e.span);
            }
            for (size_t j = 0; j < fields.size(); ++j) {
                if (program.expressions[e.arguments[j].value].type != fields[j].type) {
                    return invalid(e.span);
                }
            }
        }
        if (e.kind == ExprKind::Field) {
            const auto& base = program.types[program.expressions[e.arguments[0].value].type.value];
            if (base.kind == TypeKind::Record) {
                const auto& fields = program.records[base.aggregate].fields;
                if (e.index >= fields.size() || e.type != fields[e.index].type) {
                    return invalid(e.span);
                }
            }
        }
        if (e.kind == ExprKind::Unary) {
            if (e.op != TokenKind::Plus && e.op != TokenKind::Minus && e.op != TokenKind::Bang &&
                e.op != TokenKind::Tilde) {
                return invalid(e.span);
            }
            if (e.type != program.expressions[e.arguments[0].value].type ||
                (e.op == TokenKind::Bang && e.type != bool_type)) {
                return invalid(e.span);
            }
        }
        if (e.kind == ExprKind::Binary) {
            bool predicate = false;
            switch (e.op) {
            case TokenKind::EqualEqual:
            case TokenKind::BangEqual:
            case TokenKind::Less:
            case TokenKind::LessEqual:
            case TokenKind::Greater:
            case TokenKind::GreaterEqual:
            case TokenKind::AndAnd:
            case TokenKind::OrOr:
            case TokenKind::Implies:
                predicate = true;
                break;
            case TokenKind::Plus:
            case TokenKind::Minus:
            case TokenKind::Star:
            case TokenKind::Slash:
            case TokenKind::Percent:
            case TokenKind::WrapAdd:
            case TokenKind::WrapSub:
            case TokenKind::WrapMul:
            case TokenKind::Amp:
            case TokenKind::Pipe:
            case TokenKind::Caret:
            case TokenKind::ShiftLeft:
            case TokenKind::ShiftRight:
                break;
            default:
                return invalid(e.span);
            }
            auto operand = program.expressions[e.arguments[0].value].type;
            if (operand != program.expressions[e.arguments[1].value].type ||
                e.type != (predicate ? bool_type : operand)) {
                return invalid(e.span);
            }
        }
    }
    for (uint32_t i = 1; i < program.statements.size(); ++i) {
        const auto& s = program.statements[i];
        for (auto child : s.children) {
            if (!child || child.value >= i) {
                return invalid(s.span);
            }
        }
        if (s.expression.value >= program.expressions.size() ||
            s.variable.value >= program.variables.size()) {
            return invalid(s.span);
        }
        auto clauses = [&](const auto& clauses, bool boolean) {
            return std::all_of(clauses.begin(), clauses.end(), [&](auto expr) {
                return expr && expr.value < program.expressions.size() &&
                       (!boolean || program.expressions[expr.value].type == bool_type);
            });
        };
        if (!clauses(s.invariants, true) || !clauses(s.decreases, false)) {
            return invalid(s.span);
        }
        switch (s.kind) {
        case StmtKind::Block:
            if (s.expression || s.variable) {
                return invalid(s.span);
            }
            break;
        case StmtKind::Let:
        case StmtKind::Assign:
            if (!s.expression || !s.variable || !s.children.empty() ||
                program.variables[s.variable.value].type !=
                    program.expressions[s.expression.value].type ||
                (s.kind == StmtKind::Assign &&
                 !program.variables[s.variable.value].mutable_variable)) {
                return invalid(s.span);
            }
            break;
        case StmtKind::Assert:
        case StmtKind::If:
        case StmtKind::While:
            if (!s.expression || program.expressions[s.expression.value].type != bool_type ||
                (s.kind == StmtKind::If && (s.children.empty() || s.children.size() > 2)) ||
                (s.kind == StmtKind::While && s.children.size() != 1) ||
                (s.kind == StmtKind::Assert && !s.children.empty())) {
                return invalid(s.span);
            }
            break;
        case StmtKind::Call:
            if (!s.expression || program.expressions[s.expression.value].kind != ExprKind::Call ||
                !s.children.empty()) {
                return invalid(s.span);
            }
            break;
        case StmtKind::Return:
            if (!s.children.empty()) {
                return invalid(s.span);
            }
            break;
        case StmtKind::Reveal:
            if (s.expression || s.variable || !s.children.empty() || !s.function ||
                s.function.value >= program.functions.size() ||
                program.functions[s.function.value].mode != Mode::Specification || s.fuel > 64) {
                return invalid(s.span);
            }
            break;
        default:
            return invalid(s.span);
        }
    }
    for (const auto& [quantifier, trigger] : program.triggers) {
        if (!quantifier || quantifier >= program.expressions.size() || !trigger.binders ||
            trigger.binders > 64 || trigger.terms.empty() || trigger.terms.size() > 8) {
            return invalid({});
        }
        auto kind = program.expressions[quantifier].kind;
        auto link = quantifier;
        for (uint32_t i = 0; i < trigger.binders; ++i) {
            if (link >= program.expressions.size() || program.expressions[link].kind != kind ||
                (kind != ExprKind::Forall && kind != ExprKind::Exists) ||
                program.expressions[link].arguments.size() != 1) {
                return invalid(program.expressions[quantifier].span);
            }
            link = program.expressions[link].arguments[0].value;
        }
        for (auto term : trigger.terms) {
            if (!term || term.value >= program.expressions.size()) {
                return invalid(program.expressions[quantifier].span);
            }
        }
    }
    for (uint32_t i = 1; i < program.functions.size(); ++i) {
        const auto& f = program.functions[i];
        if (f.mode != Mode::Executable && f.mode != Mode::Specification && f.mode != Mode::Proof) {
            return invalid(f.span);
        }
        if ((f.has_external_proof() && f.mode != Mode::Proof) || f.fuel > 64 ||
            ((f.opaque || f.fuel != 1) && f.mode != Mode::Specification) ||
            (!f.generics.empty() && (f.mode == Mode::Executable || f.has_external_proof())) ||
            ((f.requirement || f.inherits) && f.mode != Mode::Executable) ||
            (f.requirement && f.inherits)) {
            return invalid(f.span);
        }
        if (f.inherits &&
            (f.inherits.value >= program.functions.size() ||
             !program.functions[f.inherits.value].requirement || !types.valid(f.self_type))) {
            return invalid(f.span);
        }
        for (auto generic : f.generics) {
            const auto& parameter = types.parameter(generic);
            if (parameter.size || !types.valid(parameter.type)) {
                return invalid(f.span);
            }
        }
        if (!valid_type(f.result) || f.name.empty() || f.parameters.size() != f.labels.size() ||
            (f.mode == Mode::Executable
                 ? !f.executable
                 : f.executable || !f.body || f.body.value >= program.statements.size() ||
                       f.partial)) {
            return invalid(f.span);
        }
        for (auto parameter : f.parameters) {
            if (!parameter || parameter.value >= program.variables.size()) {
                return invalid(f.span);
            }
        }
        for (auto dependency : f.dependencies) {
            if (!dependency || dependency.value >= program.functions.size()) {
                return invalid(f.span);
            }
        }
        for (const auto* clauses :
             {&f.preconditions, &f.postconditions, &f.modifies, &f.decreases, &f.admissibility}) {
            for (auto clause : *clauses) {
                if (!clause || clause.value >= program.expressions.size()) {
                    return invalid(f.span);
                }
                const auto& expression = program.expressions[clause.value];
                if (clauses == &f.modifies && expression.kind == ExprKind::RawMemory) {
                    if (!f.executable || f.requirement ||
                        expression.index != static_cast<uint32_t>(RawPredicate::Bytes)) {
                        return invalid(expression.span);
                    }
                    const auto& base = program.expressions[expression.arguments.front().value];
                    if (!types.pointer(program.types[base.type.value].native).writable) {
                        return invalid(expression.span);
                    }
                }
            }
        }
    }
    for (const auto& [native, logical] : program.executables) {
        if (!logical || logical.value >= program.functions.size() ||
            program.functions[logical.value].executable.value != native) {
            return invalid({});
        }
    }
    for (const auto& [name, function] : program.names) {
        if (!function || function.value >= program.functions.size() ||
            program.functions[function.value].name != name) {
            return invalid({});
        }
    }
    for (const auto& [_, body] : program.bodies) {
        for (const auto& checkpoint : body.checkpoints) {
            if (!checkpoint.statement || checkpoint.statement.value >= program.statements.size() ||
                !checkpoint.block) {
                return invalid({});
            }
        }
        for (const auto& [__, loop] : body.loops) {
            for (const auto* clauses : {&loop.invariants, &loop.decreases}) {
                for (auto clause : *clauses) {
                    if (!clause || clause.value >= program.expressions.size()) {
                        return invalid(loop.span);
                    }
                }
            }
        }
    }
    return true;
}
}
