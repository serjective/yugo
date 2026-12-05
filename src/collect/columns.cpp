#include "collect.h"
#include "column_view.h"

// Semantic rows drive ownership and borrowing, but MIR stores columns. Only checked
// row and field indexing may reach the semantic rows field.
namespace yugo::detail {
bool Collector::columnar_protocol(sem::ProtocolId protocol) const {
    auto found = protocol_names_.find("core.Columnar");
    return found != protocol_names_.end() && found->second == protocol;
}

void Collector::check_columns_contract() {
    auto columnar = protocol_names_.find("core.Columnar");
    for (auto [syntax_id, type] : records_) {
        auto& record = sem_.types.record(type);
        if (!record.columns) {
            continue;
        }
        const auto& parameters = sem_.types[type].parameters;
        bool valid = columnar != protocol_names_.end() && parameters.size() == 2 &&
                     record.fields.size() == 1 && record.fields[0].name == "rows_" &&
                     record.fields[0].mutable_field && !record.noncopyable && !record.scoped &&
                     !record.union_layout && !record.repr_c && !record.transparent &&
                     !record.alignment && !record.declared_destructor && !record.simd;
        if (valid) {
            const auto& element = sem_.types.parameter(parameters[0]);
            const auto& count = sem_.types.parameter(parameters[1]);
            auto field = record.fields[0].type;
            valid = !element.size && count.size &&
                    std::find(element.protocols.begin(), element.protocols.end(),
                              columnar->second) != element.protocols.end() &&
                    sem_.types[field].kind == sem::TypeKind::Array &&
                    sem_.types.array(field).element == element.type &&
                    sem_.types.array(field).count == sem::Size{0, parameters[1]};
        }
        if (!valid) {
            error(NodeId{syntax_id}, "E0901",
                  "core.FixedColumns differs from the compiler's contract: `@columns struct "
                  "FixedColumns<T: Columnar, const N: Int> { var rows_: [T; N] }`");
            record.columns = false;
        }
    }
    for (auto [syntax_id, type] : records_) {
        auto& record = sem_.types.record(type);
        if (!record.column_view) {
            continue;
        }
        const auto& parameters = sem_.types[type].parameters;
        bool valid = columnar != protocol_names_.end() && parameters.size() == 1 &&
                     !sem_.types.parameter(parameters[0]).size && record.fields.empty() &&
                     record.scoped && record.noncopyable == (record.column_view == 2) &&
                     !record.columns && !record.growable_columns();
        if (!valid) {
            error(NodeId{syntax_id}, "E0901",
                  "core.ColumnsRead/ColumnsWrite differ from the compiler's contract: "
                  "`@columns(\"read\") scoped struct ColumnsRead<T: Columnar> {}`, "
                  "`@columns(\"write\") noncopyable scoped struct ColumnsWrite<T: Columnar> {}`");
            record.column_view = 0;
        }
    }
    for (auto [syntax_id, type] : records_) {
        auto& record = sem_.types.record(type);
        if (!record.growable_columns()) {
            continue;
        }
        const auto& parameters = sem_.types[type].parameters;
        bool valid =
            columnar != protocol_names_.end() && parameters.size() == 1 &&
            !sem_.types.parameter(parameters[0]).size &&
            std::find(sem_.types.parameter(parameters[0]).protocols.begin(),
                      sem_.types.parameter(parameters[0]).protocols.end(),
                      columnar->second) != sem_.types.parameter(parameters[0]).protocols.end() &&
            !record.columns &&
            record.scoped == (record.column_storage == sem::ColumnStorage::Local) &&
            sem_.types[type].name == (record.column_storage == sem::ColumnStorage::Local
                                          ? "core.LocalColumns"
                                          : "core.Columns");
        if (!valid) {
            error(NodeId{syntax_id}, "E0901",
                  "growable column storage differs from the compiler's contract: "
                  "`@columns(\"growable\") struct Columns<T: Columnar>` or "
                  "`@columns(\"local\") scoped struct LocalColumns<T: Columnar>`");
            record.column_storage = sem::ColumnStorage::None;
        }
    }
}

// A row has no independently destructible value: columns own its fields.
// Reject destructors, views, immovable state, and explicit layout contracts.
void Collector::check_columnar_types() {
    for (auto [type, conformance] : columnar_types_) {
        std::string problem;
        if (sem_.types[type].kind != sem::TypeKind::Record) {
            problem = "only structs are Columnar";
        } else {
            const auto& record = sem_.types.record(type);
            if (record.union_layout) {
                problem = "a union is not Columnar";
            } else if (record.repr_c || record.packed || record.c_layout.explicit_layout ||
                       record.transparent || record.repr_ordered) {
                problem = "a record with a representation contract keeps its fields together";
            } else if (record.alignment) {
                problem = "an @align record keeps its fields together";
            } else if (record.simd || record.matrix || record.group_block || record.columns) {
                problem = "a compiler-defined record is not Columnar";
            } else if (record.scoped) {
                problem = "a scoped struct holds views and is not Columnar";
            } else if (record.immovable) {
                problem = "an immovable struct is not Columnar";
            } else if (record.declared_destructor || !record.drop_condition.empty()) {
                problem = "a Columnar struct has no deinit: each column destroys its own "
                          "elements, and a row is never destroyed whole";
            } else if (record.fields.empty()) {
                problem = "a Columnar struct needs at least one field";
            } else if (record.fields.size() > 256) {
                problem = "a Columnar struct has at most 256 fields";
            }
        }
        if (problem.empty()) {
            continue;
        }
        c_.diagnostics.emit({Severity::Error,
                             "E0361",
                             "'" + type_name(type) + "' cannot be core.Columnar: " + problem,
                             node(conformance).span,
                             {},
                             {"core.FixedColumns stores each field of a Columnar struct in its "
                              "own array"},
                             {}});
        if (sem_.types[type].kind == sem::TypeKind::Record) {
            sem_.types.record(type).columnar = false;
        }
        auto& protocols = sem_.types[type].protocols;
        protocols.erase(std::remove_if(protocols.begin(), protocols.end(),
                                       [&](auto protocol) { return columnar_protocol(protocol); }),
                        protocols.end());
    }
}

sem::TypeId Collector::column_element(sem::TypeId type) {
    if (!type || sem_.types[type].kind != sem::TypeKind::Record) {
        return {};
    }
    if (sem_.types.record(type).growable_columns()) {
        return growable_column_element(sem_.types, type);
    }
    if (!sem_.types.record(type).columns || sem_.types.record(type).fields.size() != 1) {
        return {};
    }
    auto rows = sem_.types.record(type).fields[0].type;
    return rows && sem_.types[rows].kind == sem::TypeKind::Array ? sem_.types.array(rows).element
                                                                 : sem::TypeId{};
}

sem::TypeId Collector::column_row(NodeId id, sem::TypeId base) {
    const auto syntax = node(id);
    auto index = expression(syntax.rhs(), builtin(mir::Builtin::I64));
    if (!index) {
        return {};
    }
    if (!sem_.types.integer(index)) {
        index_error(id, base, index);
        return {};
    }
    if (constant_context_ || query_context_) {
        error(id, "E0351", "core.FixedColumns rows cannot be read at compile time");
        return {};
    }
    auto element = column_element(base);
    info(id).resolution = sem::Resolution::ColumnRow;
    info(id).place = false;
    info(id).writable = info(syntax.base()).place && info(syntax.base()).writable;
    if (!sem_.types.copyable(element)) {
        column_rows_.push_back({id, function_});
    }
    if (growable_columns(base)) {
        growable_rows_.push_back({id, function_});
    }
    return element;
}

void Collector::column_field(NodeId id, NodeId row) {
    column_parts_.insert(row.value);
    row = column_row_node(row);
    column_parts_.insert(row.value);
    auto collection = node(row).base();
    auto field = info(id).target;
    auto element = info(row).type;
    info(id).resolution = sem::Resolution::ColumnField;
    info(id).place = info(collection).place;
    info(id).writable = info(collection).place && info(collection).writable &&
                        sem_.types.record(element).fields[field].mutable_field;
    if (auto type = info(collection).type; growable_columns(type)) {
        info(id).place = true;
        sem_.column_calls[id.value] = {column_accessor(id, type, field, false),
                                       column_accessor(id, type, field, true)};
    }
}

// A column row has no address: its fields live in separate arrays.
bool Collector::exclusive_column_row(NodeId value, std::string_view use) {
    if (value && node(value).kind == NodeKind::Unary && node(value).op == TokenKind::Amp) {
        value = node(value).operand();
    }
    if (!value || info(value).resolution != sem::Resolution::ColumnRow) {
        return false;
    }
    c_.diagnostics.emit({Severity::Error,
                         "E0362",
                         std::string(use) + " needs a row's address, and a row of '" +
                             type_name(info(node(column_row_node(value)).base()).type) +
                             "' has none: its fields are stored in separate columns",
                         node(value).span,
                         {},
                         {"pass or mutate one field (`&c[i].f`), or copy the row, change it and "
                          "assign it back (`var row = c[i]; ...; c[i] = row`)"},
                         {}});
    return true;
}

// Reading a noncopyable row whole would move its fields out of their columns.
void Collector::check_column_rows(sem::FunctionId function) {
    for (auto call : sem_.functions[function.value].calls) {
        const auto& callee = sem_.functions[info(call).target];
        if (!callee.syntax ||
            c_.source_modules[source_module(callee.syntax).value].name != "core") {
            continue;
        }
        if (auto view = column_view_placeholder(callee.qualified_name)) {
            sem_.column_views[call.value] = *view;
            if (view->growable() && (!sem_.names.contains(column_span_name(view->storage, false)) ||
                                     !sem_.names.contains(column_span_name(view->storage, true)))) {
                error(call, "E0901",
                      "column storage needs its matching read-span and write-span helpers");
            }
        }
    }
    auto growable = std::move(growable_rows_);
    growable_rows_.clear();
    for (auto [row, owner] : growable) {
        if (owner != function) {
            growable_rows_.push_back({row, owner});
        } else if (!column_parts_.contains(row.value)) {
            sem_.column_row_reads[row.value] = column_accessors(row, false);
        }
    }
    auto pending = std::move(column_rows_);
    column_rows_.clear();
    for (auto [row, owner] : pending) {
        if (owner != function) {
            column_rows_.push_back({row, owner});
            continue;
        }
        if (column_parts_.contains(row.value)) {
            continue;
        }
        c_.diagnostics.emit({Severity::Error,
                             "E0362",
                             "a row of '" +
                                 type_name(info(node(column_row_node(row)).base()).type) +
                                 "' cannot be read whole: its element '" +
                                 type_name(info(row).type) + "' is not Copyable",
                             node(row).span,
                             {},
                             {"read or write its fields (`c[i].f`), or assign a whole row with "
                              "`c[i] = value`"},
                             {}});
    }
}

NodeId Collector::column_row_node(NodeId row) {
    return node(row).kind == NodeKind::Name && info(row).resolution == sem::Resolution::ColumnRow
               ? NodeId{info(row).target}
               : row;
}
NodeId Collector::column_alias(NodeId id) {
    auto atom = node(id).name;
    for (auto scope = scopes_.rbegin(); scope != scopes_.rend(); ++scope) {
        if (scope->contains(atom.value) || scope->constants.contains(atom.value) ||
            scope->builders.contains(atom.value)) {
            return {};
        }
        if (auto found = scope->rows.find(atom.value); found != scope->rows.end()) {
            return found->second;
        }
    }
    return {};
}
sem::TypeId Collector::column_alias_row(NodeId id, NodeId row) {
    auto element =
        info(row).resolution == sem::Resolution::ColumnRow ? info(row).type : expression(row);
    if (!element) {
        return {};
    }
    column_parts_.insert(row.value);
    info(id).resolution = sem::Resolution::ColumnRow;
    info(id).target = row.value;
    info(id).place = false;
    info(id).writable = info(row).writable;
    if (!sem_.types.copyable(element)) {
        column_rows_.push_back({id, function_});
    }
    if (growable_columns(info(node(row).base()).type)) {
        growable_rows_.push_back({id, function_});
    }
    return info(id).type = element;
}
// Declaring Columnar grants core access to private fields for column storage.
// Generic field-count queries still resolve per concrete application.
bool Collector::columnar_access(sem::TypeId type, NodeId where) {
    if (!type || sem_.types[type].kind != sem::TypeKind::Record) {
        return false;
    }
    auto definition = sem_.types[type].definition ? sem_.types[type].definition : type;
    if (!sem_.types.record(definition).columnar) {
        return false;
    }
    auto syntax = where ? where : function_ ? sem_.functions[function_.value].syntax : NodeId{};
    return syntax && c_.source_modules[source_module(syntax).value].name == "core";
}
bool Collector::growable_columns(sem::TypeId type) {
    return type && sem_.types[type].kind == sem::TypeKind::Record &&
           sem_.types.record(type).growable_columns();
}
NodeId Collector::column_accessor(NodeId use, sem::TypeId collection, uint32_t field, bool writes) {
    auto row = node(use).kind == NodeKind::Member ? column_row_node(node(use).base())
                                                  : column_row_node(use);
    bool in_range = sem_.in_range_indexes.contains(row.value);
    auto accessor = sem_.names.find(
        column_accessor_name(sem_.types.record(collection).column_storage, writes, in_range));
    auto element = column_element(collection);
    if (accessor == sem_.names.end() || !element) {
        error(use, "E0901", "column storage needs its matching reference helpers");
        return {};
    }
    auto field_type = sem_.types.record(element).fields[field].type;
    Node call{NodeKind::Call, node(use).span};
    auto id = c_.ast.add(std::move(call));
    sem_.info.resize(c_.ast.size());
    info(id).target = accessor->second.value;
    info(id).arguments = {sem::Argument{element, {}}, sem::Argument{field_type, {}}};
    auto span =
        sem_.names.find(column_span_name(sem_.types.record(collection).column_storage, writes));
    if (span != sem_.names.end()) {
        sem_.column_spans.emplace(id.value, sem::Module::ColumnSpan{span->second, field});
    }
    sem_.functions[function_.value].calls.push_back(id);
    return id;
}
std::vector<NodeId> Collector::column_accessors(NodeId row, bool writes) {
    auto source = column_row_node(row);
    auto collection = info(node(source).base()).type;
    std::vector<NodeId> calls;
    auto element = column_element(collection);
    if (!element || sem_.types[element].kind != sem::TypeKind::Record) {
        c_.diagnostics.emit({Severity::Error,
                             "E0362",
                             std::string("a whole row of '") + type_name(collection) + "' is " +
                                 (writes ? "stored" : "read") +
                                 " field by field, which needs a concrete element type",
                             node(row).span,
                             {},
                             {"use core.FixedColumns in generic code, or read and write the "
                              "row's fields where the element type is known"},
                             {}});
        return calls;
    }
    for (uint32_t k = 0; k < sem_.types.record(element).fields.size(); ++k) {
        calls.push_back(column_accessor(row, collection, k, writes));
    }
    return calls;
}
} // namespace yugo::detail
