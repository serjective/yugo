#ifndef YUGO_PTX_SHARED_H
#define YUGO_PTX_SHARED_H
#include "yugo/mir.h"

namespace yugo::ptx {
// One slab per block. Either all of it is static or the host supplies all
// bytes at launch. Reflection and code generation must agree on padding.
struct SharedStorage {
    uint32_t bytes = 0;
    static bool supports(const mir::EntryParameter& p) {
        using Kind = mir::EntryParameter::Kind;
        return p.kind == Kind::GroupWrite || p.kind == Kind::GroupAtomics ||
               p.kind == Kind::GroupTile;
    }
    uint32_t dynamic_bytes() const {
        return bytes > 48 * 1024 ? bytes : 0;
    }
    bool append(const mir::Types& types, mir::LayoutTable& layouts, const mir::EntryParameter& p) {
        auto field = types.record(p.device).fields.front().type;
        auto layout = layouts.layout(types.pointer(field).element);
        if (!layout || !p.count || !layout->size || layout->alignment > 16 ||
            layout->size > UINT32_MAX) {
            return false;
        }
        auto stride =
            (layout->size + layout->alignment - 1) / layout->alignment * layout->alignment;
        if (p.count > (UINT32_MAX - bytes - 15) / stride) {
            return false;
        }
        bytes += static_cast<uint32_t>((p.count * stride + 15) & ~uint64_t{15});
        return true;
    }
};
} // namespace yugo::ptx
#endif
