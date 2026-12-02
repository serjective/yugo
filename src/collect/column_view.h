#ifndef YUGO_COLLECT_COLUMN_VIEW_H
#define YUGO_COLLECT_COLUMN_VIEW_H
#include "yugo/semantic.h"

namespace yugo::detail {
inline sem::ColumnStorage column_storage(sem::Types& types, sem::TypeId type) {
    return type && types[type].kind == sem::TypeKind::Record ? types.record(type).column_storage
                                                             : sem::ColumnStorage::None;
}
inline sem::TypeId growable_column_element(sem::Types& types, sem::TypeId type) {
    if (type && types[type].kind == sem::TypeKind::Record &&
        types.record(type).growable_columns() && types[type].arguments.size() == 1) {
        return types[type].arguments[0].type;
    }
    return {};
}

inline sem::TypeId owned_column_element(sem::Types& types, sem::TypeId type) {
    return column_storage(types, type) == sem::ColumnStorage::Owned
               ? growable_column_element(types, type)
               : sem::TypeId{};
}
inline sem::TypeId local_column_element(sem::Types& types, sem::TypeId type) {
    return column_storage(types, type) == sem::ColumnStorage::Local
               ? growable_column_element(types, type)
               : sem::TypeId{};
}

inline std::optional<sem::Module::ColumnView> column_view_placeholder(std::string_view name) {
    if (name == "core.fixed_columns_view" || name == "core.fixed_columns_mutable_view") {
        return sem::Module::ColumnView{name.ends_with("mutable_view"), sem::ColumnStorage::None};
    }
    if (name == "core.growable_columns_view" || name == "core.growable_columns_mutable_view") {
        return sem::Module::ColumnView{name.ends_with("mutable_view"), sem::ColumnStorage::Owned};
    }
    if (name == "core.local_columns_view" || name == "core.local_columns_mutable_view") {
        return sem::Module::ColumnView{name.ends_with("mutable_view"), sem::ColumnStorage::Local};
    }
    return std::nullopt;
}

inline const char* column_accessor_name(sem::ColumnStorage storage, bool writes, bool in_range) {
    if (storage == sem::ColumnStorage::Local) {
        if (writes) {
            return in_range ? "core.local_column_mut_in_range" : "core.local_column_mut";
        }
        return in_range ? "core.local_column_ref_in_range" : "core.local_column_ref";
    }
    if (writes) {
        return in_range ? "core.column_mut_in_range" : "core.column_mut";
    }
    return in_range ? "core.column_ref_in_range" : "core.column_ref";
}

inline const char* column_span_name(sem::ColumnStorage storage, bool writes) {
    if (storage == sem::ColumnStorage::Local) {
        return writes ? "core.local_column_write_span" : "core.local_column_read_span";
    }
    return writes ? "core.column_write_span" : "core.column_read_span";
}

struct ColumnAccessor {
    sem::ColumnStorage storage;
    bool writes;
};
inline std::optional<ColumnAccessor> column_accessor(std::string_view name) {
    for (auto storage : {sem::ColumnStorage::Owned, sem::ColumnStorage::Local}) {
        for (bool writes : {false, true}) {
            if (name == column_accessor_name(storage, writes, false) ||
                name == column_accessor_name(storage, writes, true)) {
                return ColumnAccessor{storage, writes};
            }
        }
    }
    return std::nullopt;
}
} // namespace yugo::detail
#endif
