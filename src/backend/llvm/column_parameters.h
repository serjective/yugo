#ifndef YUGO_LLVM_COLUMN_PARAMETERS_H
#define YUGO_LLVM_COLUMN_PARAMETERS_H
#include "yugo/mir.h"
#include <algorithm>
#include <vector>

namespace yugo {
// A view's span descriptors are immutable, even when its elements are writable.
// Snapshot only direct parameter fields whose descriptors cannot be replaced or
// exposed by this body. Element stores and reborrows do not change descriptors.
// Keep this analysis linear and conservative; no alias or interprocedural search.
inline std::vector<std::vector<uint32_t>> column_parameter_fields(const mir::Types& types,
                                                                  const mir::Function& function) {
    std::vector<std::vector<uint32_t>> fields(function.locals.size());
    if (function.coroutine || function.naked) {
        return fields;
    }
    std::vector<bool> eligible(function.locals.size());
    for (size_t i = 1; i < function.locals.size(); ++i) {
        const auto& local = function.locals[i];
        eligible[i] = local.parameter &&
                      (local.convention == mir::Convention::Owned ||
                       local.convention == mir::Convention::Borrowing) &&
                      types[local.type].kind == mir::TypeKind::Record &&
                      types.record(local.type).column_view &&
                      types.record(local.type).fields.size() <= 256;
    }
    for (const auto& block : function.blocks) {
        for (const auto& in : block.instructions) {
            if (in.op == mir::Op::Asm) {
                return std::vector<std::vector<uint32_t>>(function.locals.size());
            }
            if (in.result) {
                eligible[in.result.value] = false;
            }
            for (auto output : in.outputs) {
                eligible[output.value] = false;
            }
            // Passing or consuming the whole value may expose its storage.
            for (auto operand : in.operands) {
                eligible[operand.value] = false;
            }
            auto base = in.place.base.local();
            if (!base || !eligible[base.value]) {
                continue;
            }
            const auto& path = in.place.projections;
            bool field = !path.empty() && path[0].kind == mir::ProjectionKind::Field;
            bool elements =
                field && path.size() >= 2 && path[1].kind == mir::ProjectionKind::SpanIndex;
            bool descriptor = field && path.size() == 1 &&
                              (in.op == mir::Op::Load || in.op == mir::Op::SpanCount ||
                               in.op == mir::Op::SpanReborrow);
            if (elements || descriptor) {
                auto& selected = fields[base.value];
                if (std::find(selected.begin(), selected.end(), path[0].field) == selected.end()) {
                    selected.push_back(path[0].field);
                }
            } else if (in.op != mir::Op::Drop) {
                eligible[base.value] = false;
            }
        }
    }
    for (size_t i = 1; i < fields.size(); ++i) {
        auto& selected = fields[i];
        if (!eligible[i]) {
            selected.clear();
        } else {
            std::sort(selected.begin(), selected.end());
        }
    }
    return fields;
}
} // namespace yugo
#endif
