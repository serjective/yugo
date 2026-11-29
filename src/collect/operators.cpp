#include "collect.h"

namespace yugo::detail {
namespace {
struct OperatorSpec {
    const char* protocol;
    const char* requirement;
    const char* spelling;
    size_t parameters;
};
constexpr std::array<OperatorSpec, 24> operator_specs{{
    {"core.Add", "add", "+", 2},
    {"core.Subtract", "subtract", "-", 2},
    {"core.Multiply", "multiply", "*", 2},
    {"core.Divide", "divide", "/", 2},
    {"core.Remainder", "remainder", "%", 2},
    {"core.Negate", "negate", "-", 1},
    {"core.AddAssign", "add_assign", "+=", 2},
    {"core.SubtractAssign", "subtract_assign", "-=", 2},
    {"core.MultiplyAssign", "multiply_assign", "*=", 2},
    {"core.DivideAssign", "divide_assign", "/=", 2},
    {"core.RemainderAssign", "remainder_assign", "%=", 2},
    {"core.Equatable", "equals", "==", 2},
    {"core.Comparable", "compare", "<", 2},
    {"core.IndexedCollection", "at", "[]", 2},
    {"core.MutableIndexedCollection", "at_mut", "[]", 2},
    {"core.ContiguousCollection", "span", "[..<]", 1},
    {"core.MutableContiguousCollection", "mutable_span", "[..<]", 1},
    {"core.MultiplyScalar", "multiply_scalar", "*", 2},
    {"core.DivideScalar", "divide_scalar", "/", 2},
    {"core.MultiplyScalarAssign", "multiply_scalar_assign", "*=", 2},
    {"core.DivideScalarAssign", "divide_scalar_assign", "/=", 2},
    {"core.KeyedCollection", "at_key", "[]", 2},
    {"core.MutableKeyedCollection", "at_key_mut", "[]", 2},
    {"core.MutableKeyedCollection", "set_at_key", "[]=", 3},
}};
}

void Collector::declare_operator_protocols() {
    static_assert(operator_specs.size() == size_t(OperatorKind::Count));
    static constexpr std::array identity_protocols{
        "core.Iterator", "core.ViewIterator", "core.Future",  "core.AsyncIterator",
        "core.Format",   "core.Sink",         "core.Hashable"};
    auto non_generic = [&](const char* protocol_name) {
        auto protocol = protocol_names_.find(protocol_name);
        if (protocol == protocol_names_.end()) {
            return;
        }
        for (auto candidate : sem_.protocols[protocol->second.value].requirements) {
            if (sem_.functions[candidate.value].declared_generics() > 1) {
                error(sem_.functions[candidate.value].syntax, "E0251",
                      std::string("'") + protocol_name +
                          "' requirements cannot have generic parameters: the compiler calls "
                          "them directly");
            }
        }
    };
    for (auto protocol_name : identity_protocols) {
        non_generic(protocol_name);
    }
    for (const auto& spec : operator_specs) {
        non_generic(spec.protocol);
    }
    for (size_t i = 0; i < operator_specs.size(); ++i) {
        const auto& spec = operator_specs[i];
        auto protocol = protocol_names_.find(spec.protocol);
        if (protocol == protocol_names_.end()) {
            continue;
        }
        const auto& declaration = sem_.protocols[protocol->second.value];
        sem::FunctionId requirement;
        for (auto candidate : declaration.requirements) {
            if (name(sem_.functions[candidate.value].name) == spec.requirement) {
                requirement = candidate;
            }
        }
        if (!requirement) {
            error(declaration.syntax, "E0251",
                  std::string("'") + spec.protocol + "' must declare '" + spec.requirement + "'");
            continue;
        }
        if (sem_.functions[requirement.value].parameters.size() != spec.parameters) {
            error(sem_.functions[requirement.value].syntax, "E0251",
                  std::string("'") + spec.protocol + "." + spec.requirement + "' must take " +
                      std::to_string(spec.parameters - 1) + " parameter" +
                      (spec.parameters == 2 ? "" : "s"));
            continue;
        }
        operators_[i] = {protocol->second, requirement};
    }
    // `<` tests the tag of core.Ordering, so its cases must keep their order.
    auto& compare = operators_[size_t(OperatorKind::Compare)];
    auto ordering = type_names_.find("core.Ordering");
    if (compare.requirement && ordering != type_names_.end()) {
        const auto& variants = sem_.types.enumeration(ordering->second).variants;
        if (variants.size() != 3 || variants[0].name != "less" || variants[1].name != "equal" ||
            variants[2].name != "greater") {
            error(sem_.types[ordering->second].declaration, "E0251",
                  "core.Ordering must declare the cases less, equal and greater in order");
            compare = {};
        }
    }
}

std::optional<Collector::OperatorKind> Collector::binary_operator_kind(TokenKind op) {
    switch (op) {
    case TokenKind::Plus:
        return OperatorKind::Add;
    case TokenKind::Minus:
        return OperatorKind::Subtract;
    case TokenKind::Star:
        return OperatorKind::Multiply;
    case TokenKind::Slash:
        return OperatorKind::Divide;
    case TokenKind::Percent:
        return OperatorKind::Remainder;
    case TokenKind::EqualEqual:
    case TokenKind::BangEqual:
        return OperatorKind::Equals;
    case TokenKind::Less:
    case TokenKind::LessEqual:
    case TokenKind::Greater:
    case TokenKind::GreaterEqual:
        return OperatorKind::Compare;
    default:
        return std::nullopt;
    }
}

std::optional<Collector::OperatorKind> Collector::assignment_operator_kind(TokenKind op) {
    switch (op) {
    case TokenKind::AddAssign:
        return OperatorKind::AddAssign;
    case TokenKind::SubAssign:
        return OperatorKind::SubtractAssign;
    case TokenKind::MulAssign:
        return OperatorKind::MultiplyAssign;
    case TokenKind::DivAssign:
        return OperatorKind::DivideAssign;
    case TokenKind::RemAssign:
        return OperatorKind::RemainderAssign;
    default:
        return std::nullopt;
    }
}

std::optional<Collector::OperatorKind> Collector::in_place_form(OperatorKind kind) {
    switch (kind) {
    case OperatorKind::Add:
        return OperatorKind::AddAssign;
    case OperatorKind::Subtract:
        return OperatorKind::SubtractAssign;
    case OperatorKind::Multiply:
        return OperatorKind::MultiplyAssign;
    case OperatorKind::Divide:
        return OperatorKind::DivideAssign;
    case OperatorKind::Remainder:
        return OperatorKind::RemainderAssign;
    case OperatorKind::MultiplyScalar:
        return OperatorKind::MultiplyScalarAssign;
    case OperatorKind::DivideScalar:
        return OperatorKind::DivideScalarAssign;
    default:
        return std::nullopt;
    }
}

Collector::OperatorKind Collector::plain_form(OperatorKind kind) {
    switch (kind) {
    case OperatorKind::AddAssign:
        return OperatorKind::Add;
    case OperatorKind::SubtractAssign:
        return OperatorKind::Subtract;
    case OperatorKind::MultiplyAssign:
        return OperatorKind::Multiply;
    case OperatorKind::DivideAssign:
        return OperatorKind::Divide;
    case OperatorKind::RemainderAssign:
        return OperatorKind::Remainder;
    case OperatorKind::MultiplyScalarAssign:
        return OperatorKind::MultiplyScalar;
    case OperatorKind::DivideScalarAssign:
        return OperatorKind::DivideScalar;
    default:
        return kind;
    }
}

std::optional<Collector::OperatorKind> Collector::scalar_form(OperatorKind kind) {
    switch (kind) {
    case OperatorKind::Multiply:
        return OperatorKind::MultiplyScalar;
    case OperatorKind::Divide:
        return OperatorKind::DivideScalar;
    case OperatorKind::MultiplyAssign:
        return OperatorKind::MultiplyScalarAssign;
    case OperatorKind::DivideAssign:
        return OperatorKind::DivideScalarAssign;
    default:
        return std::nullopt;
    }
}

bool Collector::operator_available(OperatorKind kind, sem::TypeId self) {
    const auto& entry = operators_[size_t(kind)];
    return entry.requirement && sem_.types.conforms(self, entry.protocol);
}

void Collector::record_requirement_call(NodeId id, sem::Resolution resolution, OperatorKind kind,
                                        sem::TypeId self) {
    info(id).resolution = resolution;
    info(id).target = operators_[size_t(kind)].requirement.value;
    info(id).arguments = {{self, {}}};
    sem_.functions[function_.value].calls.push_back(id);
}

sem::TypeId Collector::resolve_operator(NodeId id, OperatorKind kind, sem::TypeId self,
                                        NodeId operand, bool commuted) {
    const auto& spec = operator_specs[size_t(kind)];
    if (constant_context_ || query_context_) {
        error(id, "E0351",
              std::string("operator '") + spec.spelling + "' on '" + type_name(self) + "' calls " +
                  spec.protocol + "." + spec.requirement + ", which cannot run at compile time");
        return {};
    }
    if (!operator_available(kind, self)) {
        if (!silence(incomplete(self))) {
            operator_conformance_error(id, kind, self, operand);
        }
        return {};
    }
    record_requirement_call(
        id, commuted ? sem::Resolution::CommutedOperator : sem::Resolution::Operator, kind, self);
    if (kind == OperatorKind::Compare) {
        return builtin(mir::Builtin::Bool);
    }
    const auto& requirement = sem_.functions[operators_[size_t(kind)].requirement.value];
    return sem_.types.substitute(requirement.result, operator_self(kind, self));
}

void Collector::operator_conformance_error(NodeId id, OperatorKind kind, sem::TypeId self,
                                           NodeId operand) {
    const auto& spec = operator_specs[size_t(kind)];
    auto spelling = node(id).kind == NodeKind::Binary && kind == OperatorKind::Equals
                        ? (node(id).op == TokenKind::BangEqual ? "!=" : "==")
                        : spec.spelling;
    bool compound = node(id).kind == NodeKind::Assign;
    if (compound) {
        spelling = operator_specs[size_t(*in_place_form(kind))].spelling;
    }
    if (kind == OperatorKind::Compare) {
        switch (node(id).op) {
        case TokenKind::LessEqual:
            spelling = "<=";
            break;
        case TokenKind::Greater:
            spelling = ">";
            break;
        case TokenKind::GreaterEqual:
            spelling = ">=";
            break;
        default:
            break;
        }
    }
    Diagnostic diagnostic{Severity::Error,
                          "E0203",
                          "'" + type_name(self) + "' does not conform to " + spec.protocol +
                              ", required by '" + spelling + "'",
                          node(id).span,
                          {},
                          {},
                          {}};
    if (operand) {
        diagnostic.labels.push_back({node(operand).span, node(id).kind == NodeKind::Unary
                                                             ? "the operand selects the operator"
                                                             : "the left operand selects the "
                                                               "operator"});
    }
    const auto& metadata = sem_.types[self];
    if (kind == OperatorKind::Multiply && metadata.definition &&
        sem_.types[metadata.definition].name == "simd.Matrix") {
        diagnostic.notes.push_back("multiply matrices with 'a @ b' or 'a.multiply(b)'");
        c_.diagnostics.emit(std::move(diagnostic));
        return;
    }
    if (metadata.kind == sem::TypeKind::Parameter) {
        diagnostic.notes.push_back(std::string("add '") + type_name(self) + ": " + spec.protocol +
                                   "' to its generic parameter");
    } else if (sem_.types.structural(self)) {
        const auto& entry = operators_[size_t(kind)];
        if (operand && node(operand).kind == NodeKind::Tuple) {
            for (auto element : c_.ast.children(operand)) {
                if (info(element).type &&
                    !sem_.types.conforms(info(element).type, entry.protocol)) {
                    diagnostic.labels.push_back(
                        {node(element).span, "'" + type_name(info(element).type) +
                                                 "' does not conform to " + spec.protocol});
                    break;
                }
            }
        }
        diagnostic.notes = structural_notes(self, entry.protocol);
        // `opt == nil` needs an Equatable payload; a pattern does not.
        bool nil_comparison = kind == OperatorKind::Equals && node(id).kind == NodeKind::Binary &&
                              (node(node(id).lhs()).kind == NodeKind::Nil ||
                               node(node(id).rhs()).kind == NodeKind::Nil);
        if (nil_comparison) {
            diagnostic.notes.push_back("test for nil without Equatable: 'if case .none = value'");
        }
    } else if ((metadata.kind == sem::TypeKind::Record || metadata.kind == sem::TypeKind::Enum) &&
               explain_condition(self, operators_[size_t(kind)].protocol, diagnostic)) {
    } else if (metadata.kind == sem::TypeKind::Record || metadata.kind == sem::TypeKind::Enum) {
        auto definition = metadata.definition ? metadata.definition : self;
        if (auto declaration = sem_.types[definition].declaration) {
            diagnostic.labels.push_back({node(declaration).span, "declared here"});
        }
        if (kind == OperatorKind::Equals || kind == OperatorKind::Compare) {
            diagnostic.notes.push_back(std::string("declare the conformance to ") + spec.protocol +
                                       "; it is derived when every field conforms");
        } else if (kind == OperatorKind::Negate) {
            diagnostic.notes.push_back(std::string("declare the conformance to ") + spec.protocol +
                                       " and implement 'func negate() -> Self'");
        } else {
            diagnostic.notes.push_back(std::string("declare the conformance to ") + spec.protocol +
                                       " and implement 'func " + spec.requirement +
                                       "(_ other: borrowing Self) -> Self'");
            if (compound) {
                const auto& in_place = operator_specs[size_t(*in_place_form(kind))];
                diagnostic.notes.push_back(std::string("'") + spelling + "' then assigns the " +
                                           "result; conform to " + in_place.protocol +
                                           " to update the value in place");
            }
        }
    } else {
        diagnostic.notes.push_back("operators are defined for built-in numeric types and for "
                                   "types that conform to the core operator protocols");
    }
    c_.diagnostics.emit(std::move(diagnostic));
}

bool Collector::user_operand(sem::TypeId type) {
    if (!type) {
        return false;
    }
    auto kind = sem_.types[type].kind;
    return (kind == sem::TypeKind::Record || kind == sem::TypeKind::Enum ||
            kind == sem::TypeKind::Parameter) &&
           !numeric_family(type).any();
}

bool Collector::numeric_literal(NodeId id) const {
    if (node(id).kind == NodeKind::Unary && node(id).op == TokenKind::Minus) {
        id = node(id).operand();
    }
    return node(id).kind == NodeKind::Integer || node(id).kind == NodeKind::Floating;
}

sem::TypeId Collector::scalar_context(OperatorKind kind, sem::TypeId self) {
    auto form = scalar_form(kind);
    if (!form || !user_operand(self)) {
        return {};
    }
    if (auto lanes = known_lanes(self)) {
        return sem_.types.array(lanes).element;
    }
    if (operator_available(*form, self)) {
        return requirement_operand(*form, self);
    }
    auto plain = plain_form(*form);
    if (plain != *form && operator_available(plain, self)) {
        return requirement_operand(plain, self);
    }
    return {};
}

sem::TypeId Collector::scalar_operator(NodeId id, OperatorKind kind, sem::TypeId lhs,
                                       sem::TypeId rhs) {
    auto form = *scalar_form(kind);
    if (user_operand(lhs) && operator_available(form, lhs) &&
        requirement_operand(form, lhs) == rhs) {
        return resolve_operator(id, form, lhs, node(id).lhs());
    }
    if (kind == OperatorKind::Multiply && user_operand(rhs) && operator_available(form, rhs) &&
        requirement_operand(form, rhs) == lhs) {
        return resolve_operator(id, form, rhs, node(id).rhs(), true);
    }
    if (!silence(incomplete(lhs) || incomplete(rhs))) {
        scalar_operator_error(id, kind, lhs, rhs);
    }
    return {};
}

void Collector::scalar_operator_error(NodeId id, OperatorKind kind, sem::TypeId lhs,
                                      sem::TypeId rhs) {
    bool compound = node(id).kind == NodeKind::Assign;
    auto spelling = operator_specs[size_t(kind)].spelling;
    auto written = kind;
    kind = plain_form(kind);
    auto form = *scalar_form(kind);
    const auto& spec = operator_specs[size_t(form)];
    const auto& plain = operator_specs[size_t(kind)];
    auto available = [&](OperatorKind wanted, sem::TypeId self) {
        return operator_available(wanted, self) ||
               (compound && operator_available(*in_place_form(wanted), self));
    };
    auto lhs_node = node(id).lhs();
    auto rhs_node = node(id).rhs();
    auto quoted = [&](sem::TypeId type) { return "'" + type_name(type) + "'"; };
    auto scalar_notes = [&](Diagnostic& diagnostic, sem::TypeId scalar, sem::TypeId actual,
                            NodeId operand) {
        auto numeric = [&](sem::TypeId type) {
            return sem_.types.integer(type) || sem_.types.floating(type);
        };
        if (numeric(scalar) && numeric(actual)) {
            diagnostic.notes.push_back("numeric conversions must be explicit, as in '" +
                                       type_name(scalar) + "(...)'");
        } else if (numeric_literal(operand) &&
                   sem_.types[scalar].kind == sem::TypeKind::Parameter) {
            diagnostic.notes.push_back("a literal takes the type " + quoted(scalar) +
                                       " only with a numeric bound, as in 'where " +
                                       type_name(scalar) + ": core.Floating'");
        }
    };
    auto conformance_notes = [&](Diagnostic& diagnostic, sem::TypeId self) {
        const auto& metadata = sem_.types[self];
        if (metadata.kind == sem::TypeKind::Parameter) {
            diagnostic.notes.push_back("add '" + type_name(self) + ": " + spec.protocol +
                                       "' to its generic parameter");
        } else {
            auto definition = metadata.definition ? metadata.definition : self;
            if (auto declaration = sem_.types[definition].declaration) {
                diagnostic.labels.push_back({node(declaration).span, "declared here"});
            }
            diagnostic.notes.push_back(std::string("declare the conformance to ") + spec.protocol +
                                       " with a 'typealias Scalar' and implement "
                                       "'func " +
                                       spec.requirement +
                                       "(_ scalar: borrowing Self.Scalar) -> Self'");
        }
        if (available(kind, self)) {
            diagnostic.notes.push_back(std::string(plain.protocol) + " takes another " +
                                       quoted(self));
        }
        if (compound) {
            diagnostic.notes.push_back(std::string("'") + spelling + "' then assigns the " +
                                       "result; conform to " +
                                       operator_specs[size_t(*in_place_form(form))].protocol +
                                       " to update the value in place");
        }
    };
    Diagnostic diagnostic{Severity::Error, "E0203", "", node(id).span, {}, {}, {}};
    bool left_form = user_operand(lhs) && available(form, lhs);
    bool right_form = !compound && kind == OperatorKind::Multiply && user_operand(rhs) &&
                      operator_available(form, rhs);
    if (left_form) {
        auto scalar = scalar_context(written, lhs);
        diagnostic.message = available(kind, lhs)
                                 ? "expected " + quoted(lhs) + " or its Scalar " + quoted(scalar) +
                                       ", found " + quoted(rhs)
                                 : "expected " + quoted(scalar) + ", the Scalar of " + quoted(lhs) +
                                       ", found " + quoted(rhs);
        diagnostic.span = node(rhs_node).span;
        diagnostic.labels.push_back({node(lhs_node).span, "the left operand selects the operator"});
        scalar_notes(diagnostic, scalar, rhs, rhs_node);
        if (user_operand(rhs)) {
            diagnostic.notes.push_back("combine " + quoted(lhs) + " with " + quoted(rhs) +
                                       " through a named method");
        }
    } else if (right_form) {
        auto scalar = requirement_operand(form, rhs);
        diagnostic.message = "expected " + quoted(scalar) + ", the Scalar of " + quoted(rhs) +
                             ", found " + quoted(lhs);
        diagnostic.span = node(lhs_node).span;
        diagnostic.labels.push_back(
            {node(rhs_node).span,
             "the right operand selects the operator when the left one is its Scalar"});
        scalar_notes(diagnostic, scalar, lhs, lhs_node);
    } else if (user_operand(lhs)) {
        diagnostic.message = quoted(lhs) + " does not conform to " + spec.protocol +
                             ", required by '" + spelling + "' with a " + quoted(rhs) + " operand";
        diagnostic.labels.push_back({node(lhs_node).span, "the left operand selects the operator"});
        conformance_notes(diagnostic, lhs);
    } else if (kind == OperatorKind::Divide) {
        diagnostic.message = "'/' cannot divide " + quoted(lhs) + " by " + quoted(rhs);
        diagnostic.labels.push_back({node(lhs_node).span, "a " + quoted(lhs) + " left operand"});
        if (operator_available(form, rhs) && requirement_operand(form, rhs) == lhs) {
            diagnostic.notes.push_back(std::string(spec.protocol) + " divides " + quoted(rhs) +
                                       " by its Scalar ('m / s'); there is no 's / m' form, so "
                                       "use a named method");
        } else {
            diagnostic.notes.push_back(std::string("'/' takes a scalar only as its right "
                                                   "operand, through ") +
                                       spec.protocol);
        }
    } else {
        diagnostic.message = quoted(rhs) + " does not conform to " + spec.protocol +
                             ", required by '*' with a left operand of type " + quoted(lhs);
        diagnostic.labels.push_back(
            {node(rhs_node).span,
             "the right operand selects the operator when the left one is its Scalar"});
        conformance_notes(diagnostic, rhs);
    }
    c_.diagnostics.emit(std::move(diagnostic));
}

void Collector::operand_mismatch(NodeId id, OperatorKind kind, sem::TypeId lhs, sem::TypeId rhs) {
    if (index_brand(lhs) && sem_.types.integer(rhs)) {
        auto operand = node(node(id).lhs()).span;
        c_.diagnostics.emit(
            {Severity::Error,
             "E0295",
             "an index of an extent has no arithmetic",
             operand,
             {},
             {"'.value' is its position as an Int; the extent's index_after, index_before and "
              "index(_:) make other indices"},
             {{{operand.file, operand.end, operand.end}, ".value", true}}});
        return;
    }
    Diagnostic diagnostic{Severity::Error,
                          "E0203",
                          "expected '" + type_name(lhs) + "', found '" + type_name(rhs) + "'",
                          node(node(id).rhs()).span,
                          {{node(node(id).lhs()).span, "the left operand selects the operator"}},
                          {},
                          {}};
    if (kind == OperatorKind::Equals && sem_.types[lhs].kind == sem::TypeKind::Enum &&
        sem_.types.enumeration(lhs).family == mir::EnumFamily::Optional) {
        auto payload = sem_.types.structural_components(lhs);
        if (!payload.empty() && payload.front() == rhs) {
            diagnostic.notes.push_back("compare with '.some(" +
                                       std::string(c_.sources.text(node(node(id).rhs()).span)) +
                                       ")'");
        }
    }
    if (kind == OperatorKind::Add || kind == OperatorKind::Subtract ||
        kind == OperatorKind::Remainder) {
        diagnostic.notes.push_back(std::string("both operands of '") +
                                   operator_specs[size_t(kind)].spelling +
                                   "' have the left operand's type; only '*' and '/' take a "
                                   "scalar operand (core.MultiplyScalar, core.DivideScalar)");
    }
    c_.diagnostics.emit(std::move(diagnostic));
}
}
