#include "collect.h"
#include "yugo/cfg/scalar_evaluation.h"
#include <algorithm>

namespace yugo::detail {
sem::TypeId Collector::match_subject(NodeId subject, MatchMode& mode) {
    auto type = expression(subject);
    if (!type) {
        return {};
    }
    mode = MatchMode::Consume;
    if (sem_.types[type].kind == sem::TypeKind::Reference) {
        auto view = sem_.types.pointer(type);
        mode = view.writable ? MatchMode::Inout : MatchMode::Borrow;
        type = view.element;
    } else if (info(subject).place && !sem_.types.copyable(type) &&
               info(subject).resolution != sem::Resolution::Global) {
        auto span = node(subject).span;
        c_.diagnostics.emit({Severity::Error,
                             "E0220",
                             "'" + type_name(type) + "' cannot be copied to match it",
                             span,
                             {},
                             {"match through a reference with 'borrow' (bindings become Ref "
                              "views), or transfer the value with 'consume'"},
                             {{{span.file, span.begin, span.begin}, "borrow ", false},
                              {{span.file, span.begin, span.begin}, "consume ", false, 1}}});
    } else {
        require_owned(subject);
    }
    if (type == builtin(mir::Builtin::Void)) {
        error(subject, "E0223", "cannot match a Void expression");
        return {};
    }
    if (auto declaration = sem_.types[type].declaration) {
        visible(declaration, subject);
    }
    return type;
}

void Collector::bind_pattern(NodeId id, sem::TypeId type, PatternNames& names) {
    const auto& syntax = node(id);
    auto atom = syntax.name.value;
    bool mut = syntax.marks & Mutable;
    names.seen.push_back(atom);
    if (names.first) {
        auto local = add_local(id, syntax.name, type, mut);
        info(id).target = local;
        names.declared.push_back({atom, local, id});
        return;
    }
    auto found = std::find_if(names.declared.begin(), names.declared.end(),
                              [&](const PatternName& name) { return name.atom == atom; });
    if (found == names.declared.end()) {
        error(id, "E0225",
              "'" + name(syntax.name) + "' is not bound by the first alternative of this arm");
        return;
    }
    auto& function = sem_.functions[function_.value];
    const auto& earlier = function.locals[found->local];
    if ((earlier.type && type && earlier.type != type) || earlier.mutable_local != mut) {
        c_.diagnostics.emit({Severity::Error,
                             "E0225",
                             "'" + name(syntax.name) + "' has type '" + type_name(type) +
                                 (mut ? "' (var)" : "'") + " here but '" + type_name(earlier.type) +
                                 (earlier.mutable_local ? "' (var)" : "'") +
                                 " in the first alternative",
                             syntax.span,
                             {{node(found->syntax).span, "first bound here"}},
                             {"every alternative of an arm binds the same names and types"},
                             {}});
    }
    info(id).target = found->local;
    function.bindings[id.value] = found->local;
}

void Collector::declare_unchecked_names(NodeId id, PatternNames& names) {
    if (!id) {
        return;
    }
    const auto& syntax = node(id);
    switch (syntax.kind) {
    case NodeKind::PatternBinding:
        if (std::none_of(names.declared.begin(), names.declared.end(),
                         [&](const PatternName& declared) { return declared.syntax == id; })) {
            auto local = add_local(id, syntax.name, {}, syntax.marks & Mutable);
            info(id).target = local;
            names.declared.push_back({syntax.name.value, local, id});
        }
        return;
    case NodeKind::PatternField:
        declare_unchecked_names(syntax.operand(), names);
        return;
    case NodeKind::PatternTuple:
    case NodeKind::PatternConstructor:
        for (auto part : c_.ast.children(id)) {
            declare_unchecked_names(part, names);
        }
        return;
    default:
        return;
    }
}

void Collector::resolve_module_constant_pattern(NodeId id) {
    const auto syntax = node(id);
    if (syntax.kind != NodeKind::PatternConstructor || syntax.op != TokenKind::Identifier ||
        (syntax.marks & Grouped) || !syntax.annotation()) {
        return;
    }
    const auto path = node(syntax.annotation());
    if (path.kind != NodeKind::Type || !c_.ast.children(syntax.annotation()).empty()) {
        return;
    }
    auto spelling = name(path.name);
    auto dot = spelling.find('.');
    if (dot == std::string::npos || dot != spelling.rfind('.')) {
        return;
    }
    auto qualifier = c_.atoms.intern(spelling.substr(0, dot));
    if (!imported_module(qualifier, id)) {
        return;
    }
    auto declaration = constant_declaration(spelling, id);
    if (!declaration || declaration->owner) {
        return;
    }
    // The parser cannot distinguish module constants from nominal constructors.
    // Normalize only declaration-backed module paths, before coverage or lowering
    // sees them. Keep ordinary member lookup so value bindings still shadow imports.
    Node base{NodeKind::Name, path.span};
    base.name = qualifier;
    base.name_offset = path.name_offset;
    base.span.end = base.span.begin + dot;
    Node member{NodeKind::Member, path.span};
    member.name = syntax.name;
    member.name_offset = path.span.end - name(syntax.name).size();
    member.set_base(c_.ast.add(base));
    Node pattern{NodeKind::PatternLiteral, syntax.span};
    pattern.set_operand(c_.ast.add(member));
    c_.ast[id] = pattern;
    sem_.info.resize(c_.ast.size());
}

bool Collector::check_constant_pattern(NodeId id, sem::TypeId type) {
    auto literal = node(id).operand();
    bool qualified = node(literal).kind == NodeKind::Member;
    auto spelling =
        qualified ? std::string(c_.sources.text(node(literal).span)) : name(node(literal).name);
    auto kind = sem_.types[type].kind;
    auto found = c_.metaprogramming.resolved.end();
    auto errors = c_.diagnostics.error_count();
    bool failed = false;
    if (auto constant_type = constant_reference(literal, &failed)) {
        found = c_.metaprogramming.resolved.find(literal.value);
        if (found == c_.metaprogramming.resolved.end()) {
            error(literal, "E0223", "a dependent constant cannot be a pattern");
            return false;
        }
    }
    if (found == c_.metaprogramming.resolved.end()) {
        if (silence(failed) || c_.diagnostics.error_count() != errors) {
            return false;
        }
        if (qualified) {
            error(literal, "E0223", "a qualified constant pattern must name a module constant");
            return false;
        }
        auto at = node(id).span;
        c_.diagnostics.emit({Severity::Error,
                             "E0223",
                             "use 'let " + spelling + "' to bind the matched value",
                             at,
                             {},
                             {"a bare name outside a constructor pattern names an integer, "
                              "Char or Bool constant to match"},
                             {{{at.file, at.begin, at.begin}, "let ", true}}});
        return false;
    }
    const auto& constant = c_.metaprogramming[found->second];
    if ((!sem_.types.integer(type) && kind != sem::TypeKind::Char && kind != sem::TypeKind::Bool) ||
        constant.type != type) {
        error(literal, "E0223",
              "constant '" + spelling + "' of type '" + type_name(constant.type) +
                  "' cannot match a value of type '" + type_name(type) + "'");
        return false;
    }
    // Like a literal pattern, a signed value is sign-extended (constants hold masked bits).
    auto value = constant.integer;
    if (sem_.types.integer(type) && sem_.types.numeric(type).is_signed) {
        value =
            static_cast<uint64_t>(cfg::scalar_signed_value(value, sem_.types.numeric(type).bits));
    }
    info(literal).type = type;
    info(literal).integer = value;
    info(id).integer = value;
    return true;
}

bool Collector::check_pattern(NodeId id, sem::TypeId type, MatchMode mode, PatternNames& names,
                              NodeId destructor) {
    resolve_module_constant_pattern(id);
    const auto syntax = node(id);
    info(id).type = type;
    auto kind = sem_.types[type].kind;
    if (names.structural && syntax.kind != NodeKind::PatternWildcard &&
        syntax.kind != NodeKind::PatternBinding && syntax.kind != NodeKind::PatternTuple &&
        !(syntax.kind == NodeKind::PatternConstructor && kind == sem::TypeKind::Record)) {
        error(id, "E0223",
              "declarations and loops require names, '_', tuple or struct patterns; "
              "use 'case' or 'switch' for conditional matching");
        return false;
    }
    switch (syntax.kind) {
    case NodeKind::PatternWildcard:
        return true;
    case NodeKind::PatternBinding: {
        if (mode == MatchMode::Consume && !sem_.types.movable(type)) {
            // Binding by value would move the part out of its subject.
            std::vector<FixIt> fixes;
            if (names.subject) {
                auto span = node(names.subject).span;
                if (node(names.subject).kind == NodeKind::Unary &&
                    node(names.subject).op == TokenKind::Consume) {
                    span.end = span.begin + 7;
                    fixes.push_back({span, "borrow", false});
                } else {
                    span.end = span.begin;
                    fixes.push_back({span, "borrow ", false});
                }
            }
            immovable_error(
                syntax.span, "'" + type_name(type) + "' is immovable; this binding would move it",
                type, {"borrow the subject to bind a reference to the value where it is"},
                std::move(fixes));
            bind_pattern(id, type, names);
            return true;
        }
        if (destructor && mode == MatchMode::Consume && !sem_.types.copyable(type)) {
            Diagnostic diagnostic{
                Severity::Error,
                "E0285",
                "cannot move a noncopyable part out of a value with deinit",
                syntax.span,
                {{node(destructor).span, "destructor-bearing value matched here"}},
                {"borrow the subject to bind views while keeping its owner intact"},
                {}};
            if (names.subject) {
                auto span = node(names.subject).span;
                if (node(names.subject).kind == NodeKind::Unary &&
                    node(names.subject).op == TokenKind::Consume) {
                    span.end = span.begin + 7;
                    diagnostic.fixes.push_back({span, "borrow", false});
                } else {
                    span.end = span.begin;
                    diagnostic.fixes.push_back({span, "borrow ", false});
                }
            }
            c_.diagnostics.emit(std::move(diagnostic));
            return false;
        }
        auto bound = mode == MatchMode::Consume
                         ? type
                         : sem_.types.pointer(type, mode == MatchMode::Inout, true);
        if ((syntax.marks & Mutable) && sem_.types.scoped(bound) &&
            !cfg::rebindable_view(sem_.types, bound) &&
            !cfg::addressable_views(sem_.types, bound)) {
            error(id, "E0217", "guard pattern bindings must be immutable");
        }
        bind_pattern(id, bound, names);
        return true;
    }
    case NodeKind::PatternLiteral: {
        auto literal = syntax.operand();
        const auto& value = node(literal);
        if (value.kind == NodeKind::Name || value.kind == NodeKind::Member) {
            return check_constant_pattern(id, type);
        }
        bool negative = value.kind == NodeKind::Unary && value.op == TokenKind::Minus &&
                        node(value.operand()).kind == NodeKind::Integer;
        if (value.kind != NodeKind::Integer && value.kind != NodeKind::Byte &&
            value.kind != NodeKind::Character && value.kind != NodeKind::Boolean &&
            value.kind != NodeKind::String && !negative) {
            error(literal, "E0223",
                  "expected a pattern: a literal, range, binding, '_', case or tuple");
            return false;
        }
        if (!sem_.types.integer(type) && kind != sem::TypeKind::Char &&
            kind != sem::TypeKind::Bool && type != builtin(mir::Builtin::String)) {
            error(id, "E0223",
                  "a literal pattern cannot match a value of type '" + type_name(type) + "'");
            return false;
        }
        auto actual = expression(literal, type);
        if (!actual) {
            return false;
        }
        mismatch(literal, type, actual);
        info(id).integer = info(literal).integer;
        if (value.kind == NodeKind::String) {
            auto equals = sem_.names.find("core.collection_equals_string");
            if (equals == sem_.names.end()) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0223",
                                     "StaticString patterns need the core module",
                                     syntax.span,
                                     {},
                                     {"add 'import core'"},
                                     {}});
                return false;
            }
            info(id).resolution = sem::Resolution::Function;
            info(id).target = equals->second.value;
            sem_.functions[function_.value].calls.push_back(id);
        }
        return actual == type;
    }
    case NodeKind::PatternRange: {
        if (!sem_.types.integer(type) && kind != sem::TypeKind::Char) {
            error(id, "E0223",
                  "a range pattern cannot match a value of type '" + type_name(type) + "'");
            return false;
        }
        for (auto bound : {syntax.lhs(), syntax.rhs()}) {
            const auto& value = node(bound);
            bool negative = value.kind == NodeKind::Unary && value.op == TokenKind::Minus &&
                            node(value.operand()).kind == NodeKind::Integer;
            if (value.kind != NodeKind::Integer && value.kind != NodeKind::Byte &&
                value.kind != NodeKind::Character && !negative) {
                error(bound, "E0223",
                      "range pattern bounds are integer, byte or character literals");
                return false;
            }
            auto actual = expression(bound, type);
            if (!actual) {
                return false;
            }
            mismatch(bound, type, actual);
            if (actual != type) {
                return false;
            }
        }
        bool signed_values = sem_.types.integer(type) && sem_.types.numeric(type).is_signed;
        auto value = [&](NodeId bound) -> __int128 {
            auto raw = info(bound).integer;
            return signed_values ? __int128{static_cast<int64_t>(raw)} : __int128{raw};
        };
        auto low = value(syntax.lhs()), high = value(syntax.rhs());
        if (syntax.op == TokenKind::RangeOpen ? low >= high : low > high) {
            error(id, "E0223", "this range pattern matches no values");
            return false;
        }
        return true;
    }
    case NodeKind::PatternConstructor:
        return check_constructor_pattern(id, type, mode, names, destructor);
    case NodeKind::PatternTuple: {
        if (kind != sem::TypeKind::Tuple) {
            error(id, "E0223",
                  "a tuple pattern cannot match a value of type '" + type_name(type) + "'");
            return false;
        }
        auto fields = sem_.types.record(type).fields;
        auto parts = c_.ast.children(id);
        if (parts.size() != fields.size()) {
            error(id, "E0223",
                  "tuple pattern has " + std::to_string(parts.size()) +
                      " elements but the value has " + std::to_string(fields.size()));
            return false;
        }
        bool valid = true;
        for (size_t i = 0; i < parts.size(); ++i) {
            valid = check_pattern(parts[i], fields[i].type, mode, names, destructor) && valid;
        }
        return valid;
    }
    default:
        error(id, "E0223", "expected a pattern");
        return false;
    }
}

// Infer omitted nominal arguments from the subject, but never erase explicit arguments
// or an alias's concrete specialization when comparing the two types.
sem::TypeId Collector::pattern_type(NodeId annotation, sem::TypeId subject) {
    const auto syntax = node(annotation);
    if (syntax.kind == NodeKind::Type && c_.ast.children(annotation).empty()) {
        auto named = named_type(name(syntax.name), annotation);
        auto definition = sem_.types[subject].definition ? sem_.types[subject].definition : subject;
        if (named == definition) {
            if (auto declaration = sem_.types[named].declaration) {
                visible(declaration, annotation);
            }
            info(annotation).type = subject;
            return subject;
        }
    }
    return resolve_type(annotation);
}

bool Collector::check_constructor_pattern(NodeId id, sem::TypeId type, MatchMode mode,
                                          PatternNames& names, NodeId destructor) {
    const auto syntax = node(id);
    const bool record = sem_.types[type].kind == sem::TypeKind::Record;
    if (!record && sem_.types[type].kind != sem::TypeKind::Enum) {
        error(id, "E0223", "a constructor pattern requires a struct or enum value");
        return false;
    }
    auto qualifier = syntax.annotation();
    if (!record && qualifier && syntax.op == TokenKind::Identifier) {
        auto path = node(qualifier);
        if (path.kind == NodeKind::TypeMember) {
            qualifier = path.projected_base();
        } else {
            auto spelling = name(path.name);
            auto dot = spelling.rfind('.');
            if (dot == std::string::npos) {
                error(id, "E0223", "an enum pattern names '.case' or 'Enum.case'");
                return false;
            }
            path.name = c_.atoms.intern(spelling.substr(0, dot));
            path.span.end = path.span.begin + dot;
            qualifier = c_.ast.add(path);
            sem_.info.resize(c_.ast.size());
        }
    }
    if (record && !qualifier) {
        error(id, "E0279", "a struct pattern must name its type");
        return false;
    }
    if (qualifier) {
        auto named = pattern_type(qualifier, type);
        if (!named || named != type) {
            if (named) {
                error(qualifier, record ? "E0279" : "E0223",
                      "this pattern names '" + type_name(named) + "' but matches '" +
                          type_name(type) + "'");
            }
            return false;
        }
    }
    complete_type_headers(type);
    sem::TypeId aggregate = type;
    std::vector<std::string> labels;
    if (!record) {
        const auto& enumeration = sem_.types.enumeration(type);
        if (syntax.op == TokenKind::Let && enumeration.family != mir::EnumFamily::Optional) {
            error(id, "E0223",
                  "'let' conditions unwrap Optional values; use 'case' for other enums");
            return false;
        }
        auto variant =
            std::find_if(enumeration.variants.begin(), enumeration.variants.end(),
                         [&](const sem::Variant& v) { return v.name == name(syntax.name); });
        if (variant == enumeration.variants.end()) {
            error(id, "E0223", "unknown enum case '" + name(syntax.name) + "'");
            return false;
        }
        info(id).target = static_cast<uint32_t>(variant - enumeration.variants.begin());
        aggregate = variant->payload;
        labels = variant->payload_labels;
    } else {
        if (!(syntax.marks & Grouped)) {
            error(id, "E0279", "a struct pattern requires parentheses and labeled fields");
            return false;
        }
        const auto& data = sem_.types.record(type);
        if (data.union_layout || data.closure || data.coroutine) {
            error(id, "E0279", "this type cannot be destructured as a struct");
            return false;
        }
        if (data.destructor || data.declared_destructor) {
            destructor = id;
        }
    }
    const auto fields = sem_.types.record(aggregate).fields;
    const auto child_span = c_.ast.children(id);
    const std::vector<NodeId> parts(child_span.begin(), child_span.end());
    sem::PatternShape shape;
    shape.fields.resize(fields.size());
    shape.preserve_owner = record && bool(destructor);
    std::unordered_map<std::string, uint32_t> slots;
    std::vector<NodeId> declarations;
    if (record && sem_.types[type].declaration) {
        for (auto member : c_.ast.children(sem_.types[type].declaration)) {
            if (node(member).kind == NodeKind::Field) {
                declarations.push_back(member);
            }
        }
    }
    for (uint32_t i = 0; i < fields.size(); ++i) {
        if (record || !labels.empty()) {
            slots.emplace(record ? fields[i].name : labels[i], i);
        }
    }
    bool valid = true, rest = false, labeled = false, positional = false;
    for (uint32_t i = 0; i < parts.size(); ++i) {
        auto part = parts[i];
        const auto field = node(part);
        if (field.kind == NodeKind::PatternRest) {
            if (!record || rest || i + 1 != parts.size()) {
                error(part, "E0279", "only a struct pattern permits one trailing '...'");
                valid = false;
            }
            rest = true;
            continue;
        }
        auto pattern = field.kind == NodeKind::PatternField ? field.operand() : part;
        auto label = field.kind == NodeKind::PatternField ? field.name : Atom{};
        uint32_t slot = i;
        if (label) {
            labeled = true;
            auto found = slots.find(name(label));
            if (found == slots.end()) {
                error(part, record ? "E0279" : "E0223",
                      "unknown pattern field '" + name(label) + "'");
                valid = false;
                continue;
            }
            slot = found->second;
        } else {
            positional = true;
            if (record) {
                error(part, "E0279", "struct pattern fields require labels");
                valid = false;
                continue;
            }
        }
        if (slot >= fields.size() || shape.fields[slot]) {
            error(part, record ? "E0279" : "E0223", "extra or repeated pattern field");
            valid = false;
            continue;
        }
        shape.fields[slot] = pattern;
        if (field.kind == NodeKind::PatternField) {
            info(part).type = fields[slot].type;
            info(part).target = slot;
        }
        if (slot < declarations.size()) {
            valid = visible(declarations[slot], part) && valid;
        }
        auto child_mode = mode == MatchMode::Inout && record && !fields[slot].mutable_field
                              ? MatchMode::Borrow
                              : mode;
        valid = check_pattern(pattern, fields[slot].type, child_mode, names, destructor) && valid;
    }
    if (!record && labeled && positional) {
        error(id, "E0287", "label every payload pattern or none of them");
        valid = false;
    }
    if (!rest &&
        std::find(shape.fields.begin(), shape.fields.end(), NodeId{}) != shape.fields.end()) {
        if (record) {
            auto insertion = syntax.span;
            insertion.begin = parts.empty() ? insertion.end - 1 : node(parts.back()).span.end;
            insertion.end = insertion.begin;
            c_.diagnostics.emit({Severity::Error,
                                 "E0279",
                                 "struct pattern must name every field or end with '...'",
                                 syntax.span,
                                 {},
                                 {"a trailing '...' ignores all unmentioned fields"},
                                 {{insertion, parts.empty() ? "..." : ", ...", false}}});
        } else {
            error(id, "E0223", "pattern requires every payload; use '_' to ignore a payload");
        }
        valid = false;
    }
    sem_.patterns[id.value] = std::move(shape);
    return valid;
}

bool Collector::check_alternatives(std::span<const NodeId> alternatives, sem::TypeId type,
                                   MatchMode mode, PatternNames& names) {
    bool valid = true;
    for (size_t i = 0; i < alternatives.size(); ++i) {
        names.first = i == 0;
        names.seen.clear();
        valid = check_pattern(alternatives[i], type, mode, names) && valid;
        if (i == 0) {
            declare_unchecked_names(alternatives[i], names);
            continue;
        }
        for (const auto& declared : names.declared) {
            if (std::find(names.seen.begin(), names.seen.end(), declared.atom) ==
                names.seen.end()) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0225",
                     "this alternative does not bind '" + name(node(declared.syntax).name) + "'",
                     node(alternatives[i]).span,
                     {{node(declared.syntax).span, "bound by the first alternative here"}},
                     {"every alternative of an arm binds the same names and types"},
                     {}});
                valid = false;
            }
        }
    }
    return valid;
}

bool Collector::check_switch(NodeId id, const std::function<bool(NodeId)>& arm_body) {
    auto syntax = node(id);
    auto mode = MatchMode::Consume;
    auto subject = match_subject(syntax.operand(), mode);
    if (!subject) {
        return false;
    }
    info(id).type = subject;
    info(id).integer = static_cast<uint64_t>(mode);
    bool default_seen = false, all_return = true, valid = true;
    std::vector<PatternRow> rows;
    auto arms_span = c_.ast.children(id);
    std::vector<NodeId> arms(arms_span.begin(), arms_span.end());
    for (auto arm_id : arms) {
        auto arm = node(arm_id);
        scopes_.emplace_back();
        auto alternatives = c_.ast.children(arm_id);
        if (alternatives.empty()) {
            if (default_seen) {
                error(arm_id, "E0223", "duplicate default arm");
            }
            default_seen = true;
            info(arm_id).target = UINT32_MAX;
        } else {
            if (default_seen) {
                error(alternatives[0], "E0223", "a default arm must follow all named cases");
            }
            info(arm_id).target = 0;
            PatternNames names;
            names.structural = syntax.op == TokenKind::For;
            names.subject = syntax.operand();
            bool checked = check_alternatives(alternatives, subject, mode, names);
            if (auto guard = arm.pattern_guard()) {
                check_arm_guard(guard, mode, names);
            }
            if (checked) {
                for (auto alternative : alternatives) {
                    rows.push_back({alternative, bool(arm.pattern_guard())});
                }
            }
            valid = valid && checked;
        }
        all_return = (arm_body ? arm_body(arm.body()) : block(arm.body())) && all_return;
        scopes_.pop_back();
    }
    // A recovered switch or subject declaration may have lost arms or cases.
    bool exhaustive = valid && (silence(recovered(id) || incomplete(subject)) ||
                                check_coverage(id, subject, rows, default_seen));
    return exhaustive && all_return;
}

// A consuming match evaluates `where` before any part moves, so a guarded arm
// copies its bindings; borrowed matches bind views and allow any payload.
void Collector::check_arm_guard(NodeId guard, MatchMode mode, const PatternNames& names) {
    if (mode == MatchMode::Consume) {
        const auto& locals = sem_.functions[function_.value].locals;
        for (const auto& declared : names.declared) {
            if (!sem_.types.copyable(locals[declared.local].type)) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0225",
                     "a 'where' guard in a consuming match copies its bindings, and '" +
                         name(node(declared.syntax).name) + "' is not Copyable",
                     node(declared.syntax).span,
                     {{node(guard).span, "guard evaluated before the payload moves"}},
                     {"match through a reference with 'switch borrow subject' to inspect "
                      "noncopyable payloads"},
                     {}});
            }
        }
    }
    auto condition = expression(guard, builtin(mir::Builtin::Bool));
    if (condition) {
        mismatch(guard, builtin(mir::Builtin::Bool), condition);
    }
}

void Collector::check_conditions(NodeId id, bool guard) {
    if (!id) {
        return;
    }
    if (node(id).kind != NodeKind::ConditionList) {
        auto condition = expression(id, builtin(mir::Builtin::Bool));
        if (condition) {
            mismatch(id, builtin(mir::Builtin::Bool), condition);
        }
        return;
    }
    std::unordered_set<uint32_t> introduced;
    for (auto item : c_.ast.children(id)) {
        if (node(item).kind != NodeKind::PatternTest) {
            check_conditions(item);
            continue;
        }
        auto mode = MatchMode::Consume;
        auto subject = match_subject(node(item).rhs(), mode);
        if (!subject) {
            PatternNames names;
            declare_unchecked_names(node(item).lhs(), names);
            continue;
        }
        info(item).type = subject;
        info(item).integer = static_cast<uint64_t>(mode);
        auto pattern = node(item).lhs();
        if (guard && node(pattern).kind == NodeKind::PatternConstructor &&
            node(pattern).op == TokenKind::Let) {
            auto bindings = c_.ast.children(pattern);
            auto source = node(item).rhs();
            if (node(source).kind == NodeKind::Unary &&
                (node(source).op == TokenKind::Consume || node(source).op == TokenKind::Borrow ||
                 node(source).op == TokenKind::Inout)) {
                source = node(source).operand();
            }
            if (bindings.size() == 1 && node(source).kind == NodeKind::Name &&
                node(bindings.front()).name == node(source).name &&
                info(source).resolution == sem::Resolution::Local &&
                !introduced.contains(node(source).name.value)) {
                auto found = scopes_.back().find(node(source).name.value);
                if (found != scopes_.back().end() && found->second == info(source).target) {
                    scopes_.back().erase(found);
                }
            }
        }
        PatternNames names;
        names.subject = node(item).rhs();
        std::vector<NodeId> single{node(item).lhs()};
        check_alternatives(single, subject, mode, names);
        for (auto binding : names.declared) {
            introduced.insert(binding.atom);
        }
    }
}

// Completion is independent of a value's contextual type. Eager operands propagate
// it; conditional operands do so only when every path stops. Closure bodies are
// checked separately and do not affect evaluating the closure value.
bool Collector::diverges(NodeId id) {
    if (!id) {
        return false;
    }
    if (info(id).no_completion || info(id).type == builtin(mir::Builtin::Never)) {
        return true;
    }
    const auto& syntax = node(id);
    // Operands have already been checked. Read their completion facts instead of
    // walking them again: a method's receiver is also its callee's base, and
    // recursively following both would make fluent call chains exponential.
    auto operand_stops = [&](NodeId operand) {
        return operand &&
               (info(operand).no_completion || info(operand).type == builtin(mir::Builtin::Never));
    };
    auto any_operand = [&] {
        auto children = c_.ast.children(id);
        return std::any_of(children.begin(), children.end(), [&](NodeId child) {
            return operand_stops(node(child).kind == NodeKind::Argument ? node(child).operand()
                                                                        : child);
        });
    };
    switch (syntax.kind) {
    case NodeKind::Return:
    case NodeKind::Break:
    case NodeKind::Continue:
        return true;
    case NodeKind::Block: {
        auto children = c_.ast.children(id);
        return std::any_of(children.begin(), children.end(),
                           [&](NodeId child) { return diverges(child); });
    }
    case NodeKind::Unsafe:
    case NodeKind::Provide:
    case NodeKind::ExtentBlock:
    case NodeKind::Scratch:
        return diverges(syntax.body());
    case NodeKind::If:
    case NodeKind::IfExpression:
        return diverges(syntax.condition()) ||
               (syntax.else_body() && diverges(syntax.body()) && diverges(syntax.else_body()));
    case NodeKind::Switch:
    case NodeKind::SwitchExpression: {
        auto arms = c_.ast.children(id);
        return operand_stops(syntax.operand()) ||
               (!arms.empty() && std::all_of(arms.begin(), arms.end(), [&](NodeId arm) {
                   return diverges(node(arm).body());
               }));
    }
    case NodeKind::ConditionList: {
        auto items = c_.ast.children(id);
        // Later conditions are skipped when an earlier condition is false.
        return !items.empty() && diverges(items.front());
    }
    case NodeKind::PatternTest:
        return operand_stops(syntax.rhs());
    case NodeKind::Guard:
        return diverges(syntax.condition());
    case NodeKind::While:
        return info(id).endless_loop || diverges(syntax.condition());
    case NodeKind::Binding:
        return operand_stops(syntax.initializer());
    case NodeKind::Argument:
    case NodeKind::ExpressionStatement:
    case NodeKind::Unary:
        return operand_stops(syntax.operand());
    case NodeKind::Binary:
        return operand_stops(syntax.lhs()) ||
               ((syntax.op != TokenKind::AndAnd && syntax.op != TokenKind::OrOr &&
                 syntax.op != TokenKind::QuestionQuestion) &&
                operand_stops(syntax.rhs()));
    case NodeKind::Assign:
    case NodeKind::Index:
        return operand_stops(syntax.lhs()) || operand_stops(syntax.rhs());
    case NodeKind::Call:
        return operand_stops(syntax.callee()) || operand_stops(info(id).receiver) || any_operand();
    case NodeKind::Member:
        return operand_stops(syntax.base());
    case NodeKind::Closure:
    case NodeKind::Handler:
        for (auto capture : c_.ast.children(syntax.captures())) {
            if (operand_stops(node(capture).initializer())) {
                return true;
            }
        }
        return false;
    case NodeKind::ArrayRepeat:
        return operand_stops(syntax.repeat_value());
    case NodeKind::Array:
    case NodeKind::Tuple:
        return any_operand();
    default:
        return false;
    }
}
} // namespace yugo::detail
