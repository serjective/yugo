#ifndef YUGO_VALUE_SOURCE_H
#define YUGO_VALUE_SOURCE_H
#include "yugo/mir.h"
#include <memory>

namespace yugo::debug {
struct OwnerState {
    bool present = false;
    std::optional<uint64_t> strong, weak;
    bool expired = false;
    std::optional<int64_t> borrows; // Kutu: 0 unborrowed, readers, -1 while written.
    std::optional<uint64_t> count, capacity;
    bool locked = false;
    std::optional<uint32_t> holder;
};
struct FrameState {
    enum class Kind { Unstarted, Suspended, Running, Completed } kind = Kind::Unstarted;
    SourceSpan suspended;
};
class ValueSource {
  public:
    virtual ~ValueSource() = default;
    virtual mir::TypeId type() const = 0;
    // Bool, integer and Char bits; the function ID of a function pointer.
    virtual std::optional<uint64_t> bits() const = 0;
    virtual std::optional<double> number() const = 0;
    virtual std::optional<std::string> text(size_t limit, uint64_t& size) const = 0;
    virtual std::optional<uint32_t> tag() const = 0;
    virtual std::optional<uint64_t> count() const = 0;
    virtual std::unique_ptr<ValueSource> child(uint64_t index) const = 0;
    // The referent of references, raw pointers, owners and guards; for `any P`
    // values the result has the concrete type.
    virtual std::unique_ptr<ValueSource> target() const = 0;
    virtual OwnerState owner() const = 0;
    virtual std::optional<FrameState> frame() const = 0;
    virtual std::optional<uint64_t> identity() const = 0;
    virtual std::string problem() const = 0;
};
}
#endif
