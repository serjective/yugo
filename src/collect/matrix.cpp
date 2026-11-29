#include "yugo/cfg/matrix.h"
#include "collect.h"
#include <algorithm>

namespace yugo::detail {
cfg::MatrixRole matrix_role(const sem::Types& types, sem::TypeId type) {
    const auto& arguments = types[type].arguments;
    if (arguments.size() != 2) {
        return cfg::MatrixRole::None;
    }
    const auto& name = types[arguments[1].type].name;
    return name == "tile.Left"          ? cfg::MatrixRole::Left
           : name == "tile.Right"       ? cfg::MatrixRole::Right
           : name == "tile.Accumulator" ? cfg::MatrixRole::Accumulator
                                        : cfg::MatrixRole::None;
}
void Collector::check_matrix_contract() {
    auto floating = protocol_names_.find("core.Floating");
    const auto& caps = c_.module.devices.empty() ? reference_device_capabilities()
                                                 : c_.module.devices.front().capabilities;
    auto lanes = cfg::matrix_lane_elements(caps);
    for (auto [syntax_id, type] : records_) {
        auto& record = sem_.types.record(type);
        if (!record.matrix) {
            continue;
        }
        const auto& parameters = sem_.types[type].parameters;
        bool valid = floating != protocol_names_.end() && parameters.size() == 2 &&
                     record.fields.size() == 1 && record.fields[0].mutable_field &&
                     !record.noncopyable && !record.scoped && !record.union_layout &&
                     !record.repr_c && !record.declared_destructor && !record.simd;
        if (valid) {
            const auto& element = sem_.types.parameter(parameters[0]);
            const auto& role = sem_.types.parameter(parameters[1]);
            auto field = record.fields[0].type;
            valid = !element.size && !role.size &&
                    std::find(element.protocols.begin(), element.protocols.end(),
                              floating->second) != element.protocols.end() &&
                    sem_.types[field].kind == sem::TypeKind::Array &&
                    sem_.types.array(field).element == element.type &&
                    sem_.types.array(field).count == sem::Size{lanes, {}};
        }
        if (!valid) {
            error(NodeId{syntax_id}, "E0901",
                  "tile.Fragment differs from the compiler's contract: `@subgroup_matrix struct "
                  "Fragment<T: core.Floating, Role> { var lanes: [T; " +
                      std::to_string(lanes) + "] }`, Copyable plain data");
            record.matrix = false;
        }
    }
}
}
