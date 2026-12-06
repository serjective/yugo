#ifndef YUGO_CFG_ENTRY_H
#define YUGO_CFG_ENTRY_H
#include <cstdint>
#include <span>
#include <string_view>

namespace yugo::cfg {
enum class TextureFormat : uint8_t { None, R32Float, Rgba16Float, Rgba32Float };
constexpr std::string_view texture_format_name(TextureFormat format) {
    switch (format) {
    case TextureFormat::R32Float:
        return "gpu.R32Float";
    case TextureFormat::Rgba16Float:
        return "gpu.Rgba16Float";
    case TextureFormat::Rgba32Float:
        return "gpu.Rgba32Float";
    default:
        return {};
    }
}
enum class EntryStage : uint8_t { Compute, Vertex, Fragment };
constexpr std::string_view entry_stage_name(EntryStage stage) {
    switch (stage) {
    case EntryStage::Vertex:
        return "vertex";
    case EntryStage::Fragment:
        return "fragment";
    default:
        return "kernel";
    }
}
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
    VertexIndex, // The vertex: first vertex of the draw + i.
    InstanceIndex,
    PixelX, // The fragment's pixel column and row (window coordinates, row 0 at the top).
    PixelY,
    FrontFacing, // Whether its triangle faces the viewer (counter-clockwise in NDC).
};
enum class InfoShape : uint8_t { Index3, Sealed, SealedCount, U32, Bool };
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
inline constexpr InfoField vertex_info[] = {
    {InfoValue::VertexIndex, InfoShape::U32},
    {InfoValue::InstanceIndex, InfoShape::U32},
};
inline constexpr InfoField fragment_info[] = {
    {InfoValue::PixelX, InfoShape::U32},
    {InfoValue::PixelY, InfoShape::U32},
    {InfoValue::FrontFacing, InfoShape::Bool},
};
constexpr std::span<const InfoField> info_fields(EntryStage stage) {
    switch (stage) {
    case EntryStage::Compute:
        return thread_info;
    case EntryStage::Vertex:
        return vertex_info;
    case EntryStage::Fragment:
        return fragment_info;
    }
    return {};
}
enum class Interpolation : uint8_t { Perspective, NoPerspective, Flat };
struct EntryVarying {
    uint32_t field = 0;
    Interpolation interpolation = Interpolation::Perspective;
    bool operator==(const EntryVarying&) const = default;
};
template <class TypeId, class FieldsOf>
bool info_contract(EntryStage stage, TypeId type, TypeId u32, TypeId boolean, FieldsOf fields_of) {
    auto spec = info_fields(stage);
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
        case InfoShape::Bool:
            if (field != boolean) {
                return false;
            }
            break;
        }
    }
    return true;
}
template <class TypeId, class FieldsOf>
bool thread_info_contract(TypeId type, TypeId u32, FieldsOf fields_of) {
    return info_contract(EntryStage::Compute, type, u32, TypeId{}, fields_of);
}
}
#endif
