#include "collect.h"
#include <algorithm>

namespace yugo::detail {
void Collector::signature(NodeId id, sem::TypeId owner, sem::ProtocolId requirement) {
    if (signature_done_.contains(id.value)) {
        return;
    }
    if (active_signatures_.size() >= c_.metaprogramming.limits.depth ||
        !active_signatures_.insert(id.value).second) {
        throw meta::Failure(node(id).span, "cycle or depth limit in compile-time function headers");
    }
    auto saved_generics = generic_context_;
    auto saved_self = self_type_;
    auto saved_scopes = std::move(scopes_);
    scopes_.clear();
    auto restore = [&] {
        generic_context_ = std::move(saved_generics);
        self_type_ = saved_self;
        scopes_ = std::move(saved_scopes);
        active_signatures_.erase(id.value);
    };
    try {
        signature_impl(id, owner, requirement);
    } catch (...) {
        restore();
        throw;
    }
    restore();
    signature_done_.insert(id.value);
}
void Collector::complete_nominal(sem::TypeId type) {
    if (!type) {
        return;
    }
    if (sem_.types[type].definition) {
        type = sem_.types[type].definition;
    }
    auto id = sem_.types[type].declaration;
    if (!id || (node(id).kind != NodeKind::Struct && node(id).kind != NodeKind::Enum)) {
        return;
    }
    if (nominal_done_.contains(type.value)) {
        return;
    }
    if (active_nominals_.size() >= c_.metaprogramming.limits.depth ||
        !active_nominals_.insert(type.value).second) {
        throw meta::Failure(node(id).span, "cycle or depth limit in compile-time type headers");
    }
    auto saved_generics = generic_context_;
    auto saved_self = self_type_;
    generic_context_ = sem_.types[type].parameters;
    self_type_ = self_application(type);
    auto restore = [&] {
        generic_context_ = std::move(saved_generics);
        self_type_ = saved_self;
        active_nominals_.erase(type.value);
    };
    const auto members_span = c_.ast.children(id);
    const std::vector<NodeId> members(members_span.begin(), members_span.end());
    std::unordered_set<uint32_t> seen;
    try {
        if (node(id).kind == NodeKind::Struct) {
            for (const auto& previous : sem_.types.record(type).fields) {
                seen.insert(c_.atoms.intern(previous.name).value);
            }
            for (auto member : members) {
                auto field = node(member);
                if (field.kind != NodeKind::Field) {
                    continue;
                }
                uint32_t visibility = field.modifiers & AccessModifiers;
                if (visibility && (visibility & (visibility - 1))) {
                    error(member, "E0242", "choose one visibility modifier");
                }
                if ((field.modifiers & (Unsafe | Static | Borrowing | Inout | Noncopyable |
                                        Immovable | Mutating | Scoped))) {
                    error(member, "E0102", "this field modifier or attribute is not supported");
                }
                auto field_type = resolve_type(field.annotation());
                auto& fields = sem_.types.record(type).fields;
                if (!seen.insert(field.name.value).second) {
                    error(member, "E0202", "duplicate stored field");
                }
                if (field_type && (field_type == sem::builtin(mir::Builtin::Void) ||
                                   field_type == sem::builtin(mir::Builtin::Never))) {
                    error(member, "E0203", "a stored field cannot have type Void or Never");
                }
                fields.push_back({name(field.name), field_type, bool(field.marks & Mutable),
                                  field.span, field.initializer()});
            }
            c_record_attributes(id, type);
        } else {
            for (const auto& previous : sem_.types.enumeration(type).variants) {
                seen.insert(c_.atoms.intern(previous.name).value);
            }
            for (auto member : members) {
                auto syntax = node(member);
                if (syntax.kind != NodeKind::EnumCase) {
                    continue;
                }
                std::vector<sem::TypeId> fields;
                std::vector<std::string> labels;
                std::vector<SourceSpan> label_spans;
                bool labeled = false, positional = false;
                for (auto field : c_.ast.children(member)) {
                    auto label = node(field).kind == NodeKind::Field ? node(field).name : Atom{};
                    auto text = name(label);
                    labeled |= bool(label);
                    positional |= !label;
                    if (label && (text == "_" ||
                                  std::find(labels.begin(), labels.end(), text) != labels.end())) {
                        error(field, "E0287",
                              "enum payload labels must be unique names other than '_'");
                    }
                    labels.push_back(text);
                    auto span = node(field).span;
                    span.end = span.begin + text.size();
                    label_spans.push_back(span);
                    auto payload_type = resolve_type(
                        node(field).kind == NodeKind::Field ? node(field).annotation() : field);
                    if (!payload_type || (payload_type == sem::builtin(mir::Builtin::Void) ||
                                          payload_type == sem::builtin(mir::Builtin::Never))) {
                        error(field, "E0203", "enum payload requires a storable type");
                        continue;
                    }
                    fields.push_back(payload_type);
                }
                auto payload = sem_.types.tuple(fields);
                auto& variants = sem_.types.enumeration(type).variants;
                if (!seen.insert(syntax.name.value).second) {
                    error(member, "E0202", "duplicate enum case");
                }
                if (labeled && positional) {
                    error(member, "E0287", "label every payload in an enum case or none of them");
                }
                if (!labeled) {
                    labels.clear();
                    label_spans.clear();
                }
                variants.push_back({name(syntax.name), payload, syntax.span,
                                    bool(syntax.marks & Conversion), std::move(labels),
                                    std::move(label_spans)});
            }
            if (sem_.types.enumeration(type).variants.empty()) {
                error(id, "E0223", "an enum requires at least one case");
            }
            raw_values(id, type);
        }
    } catch (...) {
        restore();
        throw;
    }
    restore();
    nominal_done_.insert(type.value);
}
void Collector::complete_type_headers(sem::TypeId root) {
    if (nominal_done_.size() == records_.size() + enums_.size()) {
        return;
    }
    std::vector<sem::TypeId> pending{root};
    std::unordered_set<uint32_t> seen;
    while (!pending.empty()) {
        auto type = pending.back();
        pending.pop_back();
        if (!type || !seen.insert(type.value).second) {
            continue;
        }
        if (seen.size() > 65536) {
            throw meta::Failure(sem_.types[root].origin, "type header work limit exceeded");
        }
        complete_nominal(type);
        switch (sem_.types[type].kind) {
        case sem::TypeKind::Record:
        case sem::TypeKind::Tuple:
            for (auto field : sem_.types.record(type).fields) {
                pending.push_back(field.type);
            }
            break;
        case sem::TypeKind::Enum:
            for (auto variant : sem_.types.enumeration(type).variants) {
                pending.push_back(variant.payload);
            }
            break;
        case sem::TypeKind::Array:
            pending.push_back(sem_.types.array(type).element);
            break;
        case sem::TypeKind::Pointer:
        case sem::TypeKind::Reference:
            pending.push_back(sem_.types.pointer(type).element);
            break;
        case sem::TypeKind::Owner:
            pending.push_back(sem_.types.owner(type).element);
            break;
        case sem::TypeKind::Span:
            pending.push_back(sem_.types.span(type).element);
            break;
        case sem::TypeKind::Guard:
            pending.push_back(sem_.types.guard(type).element);
            break;
        case sem::TypeKind::ManualStorage:
            pending.push_back(sem_.types.manual_storage(type).element);
            break;
        case sem::TypeKind::Cell:
            pending.push_back(sem_.types.cell(type).element);
            break;
        default:
            break;
        }
    }
}
}
