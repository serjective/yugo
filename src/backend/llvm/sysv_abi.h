#ifndef YUGO_LLVM_SYSV_ABI_H
#define YUGO_LLVM_SYSV_ABI_H
#include "yugo/mir.h"
#include <array>
#include <llvm/ADT/DenseSet.h>

namespace yugo::llvm_backend {
// SysV's two eightbyte classes for the C-compatible types Yugo supports. Vectors and
// extended floats do not cross that boundary. INTEGER wins when union fields overlap.
struct SysVValue {
    enum class Class { Empty, Integer, Float };
    std::array<Class, 2> classes{};
    bool memory = false, exhausted = false;
};
class SysVClassifier {
    const mir::Module& module_;
    mir::LayoutTable& layouts_;
    SysVValue result_;
    unsigned work_ = 0;
    // Union fields can share exponentially many paths through one type graph. A
    // type at the same byte offset contributes the same classes on every visit.
    llvm::SmallDenseSet<uint64_t, 16> visited_;

    void merge(uint64_t offset, uint64_t size, SysVValue::Class kind) {
        if (!size) {
            return;
        }
        if (offset + size > 16) {
            result_.memory = true;
            return;
        }
        for (auto i = offset / 8; i <= (offset + size - 1) / 8; ++i) {
            auto& previous = result_.classes[i];
            if (previous == SysVValue::Class::Empty || kind == SysVValue::Class::Integer) {
                previous = kind;
            }
        }
    }
    void visit(mir::TypeId id, uint64_t offset, unsigned depth) {
        if (result_.memory) {
            return;
        }
        if (depth > 128 || ++work_ > 65536) {
            result_.memory = result_.exhausted = true;
            return;
        }
        const auto& types = module_.types;
        auto layout = layouts_.layout(id).value();
        if (offset % layout.alignment || offset + layout.size > 16) {
            result_.memory = true;
            return;
        }
        if (!visited_.insert((uint64_t(id.value) << 5) | offset).second) {
            return;
        }
        if (types[id].kind == mir::TypeKind::Record) {
            const auto& record = types.record(id);
            const auto offsets = layouts_.field_offsets(id);
            for (size_t i = 0; i < record.fields.size(); ++i) {
                const auto& field = record.fields[i];
                if (field.c_layout.bitfield) {
                    auto bytes = (field.c_layout.bit_offset + field.c_layout.bit_width + 7) / 8;
                    merge(offset + offsets[i], bytes, SysVValue::Class::Integer);
                } else {
                    visit(field.type, offset + offsets[i], depth + 1);
                }
            }
        } else if (types[id].kind == mir::TypeKind::Array) {
            auto array = types.array(id);
            auto stride = layouts_.layout(array.element)->size;
            for (uint64_t i = 0; i < array.count && !result_.memory; ++i) {
                visit(array.element, offset + i * stride, depth + 1);
            }
        } else {
            merge(offset, layout.size,
                  types[id].kind == mir::TypeKind::Float ? SysVValue::Class::Float
                                                         : SysVValue::Class::Integer);
        }
    }

  public:
    SysVClassifier(const mir::Module& module, mir::LayoutTable& layouts)
        : module_(module), layouts_(layouts) {}
    SysVValue classify(mir::TypeId id) {
        visit(id, 0, 0);
        return result_;
    }
};
}
#endif
