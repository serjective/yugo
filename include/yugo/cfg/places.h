#ifndef YUGO_CFG_PLACES_H
#define YUGO_CFG_PLACES_H
#include "yugo/cfg.h"
namespace yugo::cfg {
template <class Program>
typename Program::TypeId
place_type(const Program& module, const typename Program::Function& function, const Place& place) {
    using TypeKind = typename Program::TypeKind;
    typename Program::TypeId type;
    if (place.base.is_local() && place.base && place.base.value < function.locals.size()) {
        type = function.locals[place.base.value].type;
    } else if (place.base.is_global() && place.base && place.base.value < module.globals.size()) {
        type = module.globals[place.base.value].type;
    } else {
        return {};
    }
    for (const auto& projection : place.projections) {
        if (!module.types.valid(type)) {
            return {};
        }
        auto kind = module.types[type].kind;
        if (projection.kind == ProjectionKind::Field) {
            if ((kind != TypeKind::Record && kind != TypeKind::Tuple) ||
                projection.field >= module.types.record(type).fields.size()) {
                return {};
            }
            type = module.types.record(type).fields[projection.field].type;
        } else if (projection.kind == ProjectionKind::Index) {
            if (kind != TypeKind::Array) {
                return {};
            }
            type = module.types.array(type).element;
        } else if (projection.kind == ProjectionKind::SpanIndex) {
            if (kind != TypeKind::Span) {
                return {};
            }
            type = module.types.span(type).element;
        } else if (projection.kind == ProjectionKind::Payload) {
            if (kind != TypeKind::Enum ||
                projection.field >= module.types.enumeration(type).variants.size()) {
                return {};
            }
            type = module.types.enumeration(type).variants[projection.field].payload;
        } else if (projection.kind == ProjectionKind::GuardPayload) {
            // Scoped thread handles and pending GPU submissions guard running work, not an
            // accessible payload.
            if (kind != TypeKind::Guard || pinning_guard(module.types.guard(type).kind)) {
                return {};
            }
            type = module.types.guard(type).element;
        } else if (projection.kind == ProjectionKind::OwnerPayload) {
            if (kind != TypeKind::Owner) {
                return {};
            }
            auto owner = module.types.owner(type);
            if (!shared_family(owner.kind) && owner.kind != OwnerKind::Unique) {
                return {};
            }
            type = owner.element;
        } else if (projection.kind == ProjectionKind::Dereference) {
            if (kind != TypeKind::Pointer && kind != TypeKind::Reference) {
                return {};
            }
            type = module.types.pointer(type).element;
        } else {
            return {};
        }
    }
    return type;
}
} // namespace yugo::cfg
#endif
