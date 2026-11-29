#include "collect.h"

namespace yugo::detail {
sem::Substitution Collector::operator_self(OperatorKind kind, sem::TypeId self) {
    const auto& protocol = sem_.protocols[operators_[size_t(kind)].protocol.value];
    auto parameter = std::get<sem::ParameterId>(sem_.types[protocol.self].data);
    return {{parameter.value, sem::Argument{self, {}}}};
}

sem::TypeId Collector::requirement_operand(OperatorKind kind, sem::TypeId self) {
    const auto& requirement = sem_.functions[operators_[size_t(kind)].requirement.value];
    return sem_.types.substitute(requirement.parameters[1].type, operator_self(kind, self));
}

sem::TypeId Collector::requirement_element(OperatorKind kind, sem::TypeId self) {
    const auto& requirement = sem_.functions[operators_[size_t(kind)].requirement.value];
    auto result = sem_.types.substitute(requirement.result, operator_self(kind, self));
    if (!result) {
        return {};
    }
    if (sem_.types[result].kind == sem::TypeKind::Span) {
        return sem_.types.span(result).element;
    }
    return sem_.types.pointer(result).element;
}

sem::TypeId Collector::subscript(NodeId id, sem::TypeId base) {
    auto base_node = node(id).base();
    auto index_node = node(id).rhs();
    bool keyed = operator_available(OperatorKind::AtKey, base);
    if (!keyed && !operator_available(OperatorKind::At, base)) {
        expression(index_node, builtin(mir::Builtin::I64));
        if (!silence(incomplete(base))) {
            subscript_error(id, base);
        }
        return {};
    }
    auto read = keyed ? OperatorKind::AtKey : OperatorKind::At;
    auto write = keyed ? OperatorKind::AtKeyMut : OperatorKind::AtMut;
    if (keyed) {
        auto key = requirement_operand(read, base);
        auto index = expression(index_node, key);
        if (!index || !key) {
            return {};
        }
        if (index != key) {
            key_mismatch(id, base, key, index);
            return {};
        }
    } else if (auto index = expression(index_node, builtin(mir::Builtin::I64));
               index && !sem_.types.integer(index)) {
        index_error(id, base, index);
    }
    if (constant_context_ || query_context_) {
        error(id, "E0351",
              "subscript on '" + type_name(base) + "' calls " +
                  (keyed ? "core.KeyedCollection.at_key" : "core.IndexedCollection.at") +
                  ", which cannot run at compile time");
        return {};
    }
    auto element = requirement_element(read, base);
    if (!element) {
        return {};
    }
    // A write context seen by an earlier typing keeps its requirement (write contexts are
    // syntactic).
    bool set = info(id).resolution == sem::Resolution::SubscriptSet;
    bool written = info(id).resolution == sem::Resolution::Subscript &&
                   info(id).target == operators_[size_t(write)].requirement.value;
    record_requirement_call(id, set ? sem::Resolution::SubscriptSet : sem::Resolution::Subscript,
                            set       ? OperatorKind::SetAtKey
                            : written ? write
                                      : read,
                            base);
    info(id).place = true;
    info(id).writable =
        operator_available(write, base) && info(base_node).place && info(base_node).writable;
    return element;
}

void Collector::mutable_subscript(NodeId id) {
    if (info(id).resolution != sem::Resolution::Subscript) {
        return;
    }
    auto base = info(node(id).base()).type;
    auto write = operator_available(OperatorKind::AtKey, base) ? OperatorKind::AtKeyMut
                                                               : OperatorKind::AtMut;
    if (operator_available(write, base)) {
        info(id).target = operators_[size_t(write)].requirement.value;
    }
}

// Only direct plain keyed assignment may insert. Compound assignment, projected
// writes, and inout access require an existing key.
void Collector::subscript_assignment(NodeId place) {
    if (node(place).kind != NodeKind::Index ||
        info(place).resolution != sem::Resolution::Subscript || !info(place).writable) {
        return;
    }
    auto base = info(node(place).base()).type;
    if (!operator_available(OperatorKind::AtKey, base) ||
        !operator_available(OperatorKind::SetAtKey, base)) {
        return;
    }
    info(place).resolution = sem::Resolution::SubscriptSet;
    info(place).target = operators_[size_t(OperatorKind::SetAtKey)].requirement.value;
    auto key = node(place).rhs();
    if (info(key).place && !sem_.types.copyable(info(key).type)) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0220",
             "'" + type_name(info(key).type) + "' cannot be copied",
             node(key).span,
             {},
             {"'c[k] = v' moves the key into core.MutableKeyedCollection.set_at_key; "
              "write 'c[consume k] = v', or change an existing value in place "
              "('c[k] += v', 'c[k].field = v')"},
             {}});
    }
}

void Collector::index_error(NodeId id, sem::TypeId base, sem::TypeId index) {
    const auto& metadata = sem_.types[base];
    bool builtin_base = metadata.kind == sem::TypeKind::Array ||
                        metadata.kind == sem::TypeKind::Span ||
                        metadata.kind == sem::TypeKind::Pointer;
    bool tuple = sem_.types[index].kind == sem::TypeKind::Tuple;
    Diagnostic diagnostic{Severity::Error,
                          "E0203",
                          tuple ? "'" + type_name(base) + "' takes one integer index, found '" +
                                      type_name(index) + "'"
                                : std::string("index must be an integer"),
                          node(node(id).rhs()).span,
                          {},
                          {},
                          {}};
    if (builtin_base) {
        if (tuple && metadata.kind == sem::TypeKind::Array) {
            diagnostic.notes.push_back("index nested arrays one level at a time: 'a[i][j]'");
        }
    } else {
        diagnostic.notes.push_back(std::string("a ") + (tuple ? "multi-index or key" : "key") +
                                   " subscript requires core.KeyedCollection (Key, Value, "
                                   "at_key(_:))");
    }
    c_.diagnostics.emit(std::move(diagnostic));
}

void Collector::key_mismatch(NodeId id, sem::TypeId base, sem::TypeId key, sem::TypeId index) {
    auto base_node = node(id).base();
    Diagnostic diagnostic{Severity::Error,
                          "E0203",
                          "expected '" + type_name(key) + "', found '" + type_name(index) + "'",
                          node(node(id).rhs()).span,
                          {{node(base_node).span,
                            "'" + type_name(base) + "' is indexed by key (core.KeyedCollection)"}},
                          {},
                          {}};
    if (sem_.types.integer(index) && operator_available(OperatorKind::At, base)) {
        diagnostic.notes.push_back("call 'at(_:)' for positional access; core.KeyedCollection "
                                   "takes precedence for '[]'");
    }
    if (sem_.types[key].kind == sem::TypeKind::Tuple) {
        auto components = sem_.types.record(key).fields.size();
        if (sem_.types[index].kind != sem::TypeKind::Tuple ||
            sem_.types.record(index).fields.size() != components) {
            std::string written;
            for (size_t i = 0; i < components; ++i) {
                written += (i ? ", " : "") + std::string(1, char('i' + std::min<size_t>(i, 17)));
            }
            auto collection = node(base_node).kind == NodeKind::Name
                                  ? std::string(c_.sources.text(node(base_node).span))
                                  : std::string("c");
            diagnostic.notes.push_back("the key has " + std::to_string(components) +
                                       " components: write '" + collection + "[" + written + "]'");
        }
    }
    auto numeric = [&](sem::TypeId type) {
        return sem_.types.integer(type) || sem_.types.floating(type);
    };
    if (numeric(key) && numeric(index)) {
        diagnostic.notes.push_back("numeric conversions must be explicit");
    }
    c_.diagnostics.emit(std::move(diagnostic));
}

void Collector::subscript_error(NodeId id, sem::TypeId base) {
    Diagnostic diagnostic{Severity::Error,
                          "E0203",
                          "'" + type_name(base) + "' cannot be indexed",
                          node(id).span,
                          {},
                          {"indexing applies to fixed arrays, spans, raw pointers and types that "
                           "conform to core.IndexedCollection (Element, count(), at(_:)) or "
                           "core.KeyedCollection (Key, Value, at_key(_:))"},
                          {}};
    const auto& metadata = sem_.types[base];
    if (metadata.kind == sem::TypeKind::Reference) {
        diagnostic.notes.push_back("index the referenced collection: 'r.pointee[i]'");
    } else if (metadata.kind == sem::TypeKind::Parameter) {
        auto index = info(node(id).rhs()).type;
        bool positional = !index || sem_.types.integer(index);
        diagnostic.notes.push_back("add '" + type_name(base) + ": core." +
                                   (positional ? "IndexedCollection" : "KeyedCollection") +
                                   "' to its generic parameter");
    } else if (operators_[size_t(OperatorKind::At)].requirement && metadata.definition &&
               sem_.types[metadata.definition].protocols.end() !=
                   std::find(sem_.types[metadata.definition].protocols.begin(),
                             sem_.types[metadata.definition].protocols.end(),
                             operators_[size_t(OperatorKind::At)].protocol)) {
        diagnostic.notes.push_back(
            "a container of views does not conform to the collection protocols; index its "
            "span() instead");
    }
    c_.diagnostics.emit(std::move(diagnostic));
}

void Collector::explain_subscript_write(NodeId place, Diagnostic& diagnostic) {
    while (place && (node(place).kind == NodeKind::Member || node(place).kind == NodeKind::Index)) {
        if (node(place).kind == NodeKind::Index &&
            (info(place).resolution == sem::Resolution::Subscript ||
             info(place).resolution == sem::Resolution::SubscriptSet)) {
            auto base = info(node(place).base()).type;
            bool keyed = operator_available(OperatorKind::AtKey, base);
            auto write = keyed ? OperatorKind::AtKeyMut : OperatorKind::AtMut;
            auto protocol = keyed ? std::string("core.MutableKeyedCollection")
                                  : std::string("core.MutableIndexedCollection");
            if (!operator_available(write, base)) {
                diagnostic.notes = {"'" + type_name(base) +
                                    "' does not support assignment through subscripts: it "
                                    "does not conform to " +
                                    protocol};
                if (!keyed && type_name(base).starts_with("core.Array<")) {
                    diagnostic.notes.push_back(
                        "a core.Array is immutable; copy it into a core.Buffer with "
                        "core.copy_to_buffer to change its elements");
                } else if (!keyed && type_name(base).starts_with("sync.Array<")) {
                    diagnostic.notes.push_back(
                        "a sync.Array is immutable; copy it into a core.Buffer with "
                        "sync.copy_to_buffer to change its elements");
                } else if (sem_.types[base].kind == sem::TypeKind::Parameter) {
                    diagnostic.notes.push_back("add '" + type_name(base) + ": " + protocol +
                                               "' to its generic parameter");
                }
                return;
            }
            if (!info(node(place).base()).place) {
                diagnostic.notes = {"bind the collection to a 'var' before changing its elements"};
                return;
            }
        }
        place = node(place).base();
    }
}
} // namespace yugo::detail
