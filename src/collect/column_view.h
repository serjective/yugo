#ifndef YUGO_COLLECT_COLUMN_VIEW_H
#define YUGO_COLLECT_COLUMN_VIEW_H
#include "yugo/semantic.h"

namespace yugo::detail {
inline sem::TypeId growable_column_element(sem::Types& types, sem::TypeId type) {
    if (type && types[type].kind == sem::TypeKind::Record && types.record(type).growable_columns &&
        types[type].arguments.size() == 1) {
        return types[type].arguments[0].type;
    }
    return {};
}

inline std::optional<sem::Module::ColumnView> column_view_placeholder(std::string_view name) {
    if (name == "core.fixed_columns_view" || name == "core.fixed_columns_mutable_view") {
        return sem::Module::ColumnView{name.ends_with("mutable_view"), false};
    }
    if (name == "core.growable_columns_view" || name == "core.growable_columns_mutable_view") {
        return sem::Module::ColumnView{name.ends_with("mutable_view"), true};
    }
    return std::nullopt;
}

inline const char* column_accessor_name(bool writes, bool in_range) {
    if (writes) {
        return in_range ? "core.column_mut_in_range" : "core.column_mut";
    }
    return in_range ? "core.column_ref_in_range" : "core.column_ref";
}

inline std::optional<bool> column_accessor_writes(std::string_view name) {
    if (name == column_accessor_name(true, false) || name == column_accessor_name(true, true)) {
        return true;
    }
    if (name == column_accessor_name(false, false) || name == column_accessor_name(false, true)) {
        return false;
    }
    return std::nullopt;
}
}
#endif
