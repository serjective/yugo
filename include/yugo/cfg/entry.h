#ifndef YUGO_CFG_ENTRY_H
#define YUGO_CFG_ENTRY_H
#include <cstdint>
#include <span>

namespace yugo::cfg {
enum class InfoValue : uint8_t {
    Position,
    LocalPosition,
    GroupPosition,
    GridSize,
    GroupSize,
    ThreadIndex, // The linear index in the grid (sealed: unique per thread).
    LocalIndex,  // The linear index in the group (sealed), and the group's thread count.
    SubgroupLane,
    SubgroupIndex,
    SubgroupSize,
    GroupIndex,
};
enum class InfoShape : uint8_t { Index3, Sealed, SealedCount, U32 };
struct InfoField {
    InfoValue value;
    InfoShape shape;
};
inline constexpr InfoField thread_info[] = {
    {InfoValue::Position, InfoShape::Index3},        {InfoValue::LocalPosition, InfoShape::Index3},
    {InfoValue::GroupPosition, InfoShape::Index3},   {InfoValue::GridSize, InfoShape::Index3},
    {InfoValue::GroupSize, InfoShape::Index3},       {InfoValue::ThreadIndex, InfoShape::Sealed},
    {InfoValue::LocalIndex, InfoShape::SealedCount}, {InfoValue::SubgroupLane, InfoShape::U32},
    {InfoValue::SubgroupIndex, InfoShape::U32},      {InfoValue::SubgroupSize, InfoShape::U32},
    {InfoValue::GroupIndex, InfoShape::Sealed},
};
template <class TypeId, class FieldsOf>
bool thread_info_contract(TypeId type, TypeId u32, FieldsOf fields_of) {
    auto spec = std::span(thread_info);
    auto fields = fields_of(type);
    if (!fields || fields->size() != spec.size()) {
        return false;
    }
    for (size_t i = 0; i < spec.size(); ++i) {
        TypeId field = (*fields)[i].type;
        auto inner = fields_of(field);
        switch (spec[i].shape) {
        case InfoShape::Index3:
            if (!inner || inner->size() != 3 || (*inner)[0].type != u32 ||
                (*inner)[1].type != u32 || (*inner)[2].type != u32) {
                return false;
            }
            break;
        case InfoShape::Sealed:
        case InfoShape::SealedCount: {
            size_t words = spec[i].shape == InfoShape::Sealed ? 1 : 2;
            if (!inner || inner->size() < words) {
                return false;
            }
            for (size_t w = 0; w < words; ++w) {
                if ((*inner)[w].type != u32) {
                    return false;
                }
            }
            break;
        }
        case InfoShape::U32:
            if (field != u32) {
                return false;
            }
            break;
        }
    }
    return true;
}
}
#endif
