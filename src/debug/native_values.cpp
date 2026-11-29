#include "yugo/cfg/scalar.h"
#include "yugo/debug.h"
#include "yugo/runtime.h"
#include <cstring>
#include <unordered_map>

namespace yugo::debug {
namespace {
using mir::OwnerKind;
using mir::TypeKind;
constexpr uint64_t word = 8;
constexpr size_t read_limit = 1 << 20;

struct NativeContext {
    const mir::Module& module;
    mir::LayoutTable& layouts;
    TargetMemory& memory;
    std::unordered_map<std::string, uint32_t> functions;
    NativeContext(const mir::Module& source, mir::LayoutTable& table, TargetMemory& target)
        : module(source), layouts(table), memory(target) {}
    std::optional<uint32_t> function(const std::string& symbol) {
        if (functions.empty()) {
            for (uint32_t i = 1; i < module.functions.size(); ++i) {
                if (!module.functions[i].symbol.empty()) {
                    functions.emplace(module.functions[i].symbol, i);
                }
            }
        }
        auto found = functions.find(symbol);
        return found != functions.end() ? std::optional<uint32_t>(found->second) : std::nullopt;
    }
};

class NativeValue final : public ValueSource {
    std::shared_ptr<NativeContext> context_;
    mir::TypeId type_;
    uint64_t address_;
    std::string problem_;
    cfg::CFieldLayout c_field_;

    const mir::Types& types() const {
        return context_->module.types;
    }
    std::unique_ptr<ValueSource> at(mir::TypeId type, uint64_t address) const {
        return std::make_unique<NativeValue>(context_, type, address, std::string{});
    }
    std::unique_ptr<ValueSource> broken(std::string problem) const {
        return std::make_unique<NativeValue>(context_, type_, address_, std::move(problem));
    }
    std::optional<uint64_t> load(uint64_t address, size_t size) const {
        uint64_t value = 0;
        if (size > sizeof value || !context_->memory.read(address, &value, size)) {
            return {};
        }
        return value; // Little-endian targets only (arm64 macOS and Linux).
    }
    std::optional<uint64_t> size() const {
        auto layout = context_->layouts.layout(type_);
        return layout ? std::optional<uint64_t>(layout->size) : std::nullopt;
    }
    mir::TypeId concrete(mir::TypeId element, uint64_t witness_word) const {
        if (types()[element].kind != TypeKind::Dynamic) {
            return element;
        }
        auto witness = load(address_ + witness_word, word);
        if (!witness) {
            return element;
        }
        auto symbol = context_->memory.symbol(*witness);
        if (symbol.empty()) {
            return element;
        }
        for (const auto& candidate : context_->module.witnesses) {
            if (candidate.symbol == symbol) {
                return candidate.concrete;
            }
        }
        return element;
    }
    std::optional<OwnerKind> family() const {
        auto kind = types()[type_].kind;
        if (kind == TypeKind::Owner) {
            return types().owner(type_).kind;
        }
        if (kind == TypeKind::Guard) {
            return cfg::guard_owner(types().guard(type_).kind);
        }
        return {};
    }
    std::optional<uint64_t> control() const {
        return family() ? load(address_, word) : std::nullopt;
    }

  public:
    NativeValue(std::shared_ptr<NativeContext> context, mir::TypeId type, uint64_t address,
                std::string problem)
        : context_(std::move(context)), type_(type), address_(address),
          problem_(std::move(problem)) {
        if (problem_.empty() && !address_ && size().value_or(0)) {
            problem_ = "null address";
        }
    }
    mir::TypeId type() const override {
        return type_;
    }
    std::optional<uint64_t> bits() const override {
        if (!problem_.empty()) {
            return {};
        }
        auto kind = types()[type_].kind;
        if (c_field_.bitfield) {
            // A packed bitfield can occupy nine bytes despite carrying at most 64 bits.
            uint8_t bytes[9]{};
            auto count = (c_field_.bit_offset + c_field_.bit_width + 7) / 8;
            if (!context_->memory.read(address_, bytes, count)) {
                return {};
            }
            uint64_t value = 0;
            for (unsigned bit = 0; bit < c_field_.bit_width; ++bit) {
                unsigned storage = c_field_.bit_offset + bit;
                value |= uint64_t((bytes[storage / 8] >> (storage % 8)) & 1) << bit;
            }
            if (kind == TypeKind::Integer && types().numeric(type_).is_signed &&
                c_field_.bit_width < 64 && (value & (uint64_t{1} << (c_field_.bit_width - 1)))) {
                value |= ~uint64_t{0} << c_field_.bit_width;
            }
            return value;
        }
        if (kind == TypeKind::Bool) {
            return load(address_, 1);
        }
        if (kind == TypeKind::Char || kind == TypeKind::Integer) {
            return load(address_, types().numeric(type_).bits / 8);
        }
        if (kind == TypeKind::Function) {
            // The interpreter's function pointers are function IDs; match by symbol.
            auto pointer = load(address_, word);
            if (!pointer) {
                return {};
            }
            auto id = context_->function(context_->memory.symbol(*pointer));
            return id ? std::optional<uint64_t>(*id) : std::nullopt;
        }
        return {};
    }
    std::optional<double> number() const override {
        if (!problem_.empty() || types()[type_].kind != TypeKind::Float) {
            return {};
        }
        auto bits = types().numeric(type_).bits;
        auto raw = load(address_, bits / 8);
        if (!raw) {
            return {};
        }
        return cfg::float_from_bits(*raw, cfg::float_format_of(types(), type_));
    }
    std::optional<std::string> text(size_t limit, uint64_t& total) const override {
        if (!problem_.empty() || types()[type_].kind != TypeKind::String) {
            return {};
        }
        auto data = load(address_, word);
        auto count = load(address_ + word, word);
        if (!data || !count) {
            return {};
        }
        total = *count;
        std::string bytes(static_cast<size_t>(std::min<uint64_t>(
                              {*count, static_cast<uint64_t>(limit), read_limit})),
                          '\0');
        if (!bytes.empty() && !context_->memory.read(*data, bytes.data(), bytes.size())) {
            return {};
        }
        return bytes;
    }
    std::optional<uint32_t> tag() const override {
        if (!problem_.empty() || types()[type_].kind != TypeKind::Enum) {
            return {};
        }
        // A @repr enum stores its case's raw value; bits that are no case have no tag.
        const auto& data = types().enumeration(type_);
        auto shape = context_->layouts.enum_shape(type_);
        if (!shape) {
            return {};
        }
        if (shape->kind == cfg::EnumShape::Kind::Represented) {
            auto bits = types().numeric(data.representation).bits;
            auto stored = load(address_, bits / 8);
            for (size_t i = 0; stored && i < data.raw_values.size(); ++i) {
                if (data.raw_values[i] == *stored) {
                    return static_cast<uint32_t>(i);
                }
            }
            return {};
        }
        if (shape->kind == cfg::EnumShape::Kind::Niche) {
            // The niche word is null exactly for the empty case.
            auto niche = load(address_ + shape->niche_offset, word);
            return niche ? std::optional<uint32_t>(*niche ? shape->dataful : shape->empty)
                         : std::nullopt;
        }
        auto tag = load(address_, 4);
        return tag ? std::optional<uint32_t>(static_cast<uint32_t>(*tag)) : std::nullopt;
    }
    std::optional<uint64_t> count() const override {
        if (!problem_.empty()) {
            return {};
        }
        auto kind = types()[type_].kind;
        if (kind == TypeKind::Array) {
            return types().array(type_).count;
        }
        if (kind == TypeKind::Span) {
            return load(address_ + word, word);
        }
        if (family() == OwnerKind::Storage) {
            auto block = control();
            return block && *block ? load(*block + YUGO_STORAGE_COUNT_OFFSET, word) : std::nullopt;
        }
        return {};
    }
    std::unique_ptr<ValueSource> child(uint64_t index) const override {
        if (!problem_.empty()) {
            return {};
        }
        auto kind = types()[type_].kind;
        if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            const auto& record = types().record(type_);
            const auto& offsets = context_->layouts.field_offsets(type_);
            if (record.union_layout || index >= record.fields.size() || index >= offsets.size()) {
                return {};
            }
            auto value = std::make_unique<NativeValue>(context_, record.fields[index].type,
                                                       address_ + offsets[index], std::string{});
            value->c_field_ = record.fields[index].c_layout;
            return value;
        }
        if (kind == TypeKind::Array) {
            auto array = types().array(type_);
            auto element = context_->layouts.layout(array.element);
            if (index >= array.count || !element) {
                return {};
            }
            return at(array.element, address_ + index * element->size);
        }
        if (kind == TypeKind::Cell && index == 0) {
            return at(types().cell(type_).element, address_);
        }
        if (kind == TypeKind::Enum) {
            auto tag = this->tag();
            const auto& variants = types().enumeration(type_).variants;
            auto offset = context_->layouts.payload_offset(type_);
            if (!tag || *tag >= variants.size() || !offset) {
                return {};
            }
            auto payload = variants[*tag].payload;
            auto payload_kind = types()[payload].kind;
            NativeValue inner(context_, payload, address_ + *offset, {});
            if (payload_kind == TypeKind::Tuple || payload_kind == TypeKind::Record) {
                return inner.child(index);
            }
            return index == 0 && payload != mir::builtin(mir::Builtin::Void)
                       ? at(payload, address_ + *offset)
                       : nullptr;
        }
        if (kind == TypeKind::Span) {
            auto element = types().span(type_).element;
            auto data = load(address_, word);
            auto count = load(address_ + word, word);
            auto layout = context_->layouts.layout(element);
            if (!data || !count || index >= *count || !layout) {
                return {};
            }
            return at(element, *data + index * layout->size);
        }
        if (family() == OwnerKind::Storage) {
            auto block = control();
            if (!block || !*block) {
                return {};
            }
            auto element = types().owner(type_).element;
            auto layout = context_->layouts.layout(element);
            auto count = load(*block + YUGO_STORAGE_COUNT_OFFSET, word);
            auto begin = load(*block + YUGO_STORAGE_BEGIN_OFFSET, word);
            if (!layout || !count || !begin || index >= *count) {
                return {};
            }
            auto data = *block + yugo_storage_data_offset(layout->alignment);
            return at(element, data + (*begin + index) * layout->size);
        }
        return {};
    }
    std::unique_ptr<ValueSource> target() const override {
        if (!problem_.empty()) {
            return {};
        }
        auto kind = types()[type_].kind;
        if (kind == TypeKind::Reference || kind == TypeKind::Pointer) {
            auto pointer = load(address_, word);
            if (!pointer) {
                return broken("unreadable memory");
            }
            if (!*pointer) {
                return {};
            }
            return at(concrete(types().pointer(type_).element, word), *pointer);
        }
        auto owner = family();
        if (!owner || !cfg::owner_has_payload(*owner) || *owner == OwnerKind::Storage ||
            *owner == OwnerKind::Thread) {
            return {};
        }
        auto block = control();
        if (!block || !*block) {
            return {};
        }
        auto element =
            kind == TypeKind::Owner ? types().owner(type_).element : types().guard(type_).element;
        if (cfg::shared_family(*owner) || cfg::weak_family(*owner) || *owner == OwnerKind::Unique) {
            if (*owner != OwnerKind::Unique) {
                auto strong = load(*block + YUGO_SHARED_STRONG_OFFSET, 4);
                if (!strong || !*strong) {
                    return {};
                }
            }
            auto payload = concrete(element, word);
            auto layout = context_->layouts.layout(payload);
            if (!layout) {
                return {};
            }
            return at(payload, *block + yugo_owner_payload_offset(layout->alignment));
        }
        auto data = load(*block + YUGO_PAYLOAD_DATA_OFFSET, word);
        if (!data || !*data) {
            return {};
        }
        return at(concrete(element, word), *data);
    }
    OwnerState owner() const override {
        OwnerState state;
        auto owner = family();
        if (!problem_.empty() || !owner) {
            return state;
        }
        auto block = control();
        if (!block || !*block) {
            return state;
        }
        state.present = true;
        switch (*owner) {
        case OwnerKind::Shared:
        case OwnerKind::Weak:
        case OwnerKind::AtomicShared:
        case OwnerKind::AtomicWeak:
            state.strong = load(*block + YUGO_SHARED_STRONG_OFFSET, 4);
            state.weak = load(*block + YUGO_SHARED_WEAK_OFFSET, 4);
            state.expired = state.strong == uint64_t{0};
            break;
        case OwnerKind::Kutu:
            if (auto borrows = load(*block + YUGO_KUTU_BORROWS_OFFSET, word)) {
                state.borrows = static_cast<int64_t>(*borrows);
            }
            break;
        case OwnerKind::Storage:
            state.count = load(*block + YUGO_STORAGE_COUNT_OFFSET, word);
            state.capacity = load(*block + YUGO_STORAGE_CAPACITY_OFFSET, word);
            break;
        default:
            // Mutex lock state lives in the platform lock and is not decoded.
            break;
        }
        return state;
    }
    std::optional<FrameState> frame() const override {
        return {}; // Native coroutine frame state is not decoded yet.
    }
    std::optional<uint64_t> identity() const override {
        if (!problem_.empty()) {
            return {};
        }
        if (family()) {
            auto block = control();
            return block && *block ? block : std::nullopt;
        }
        auto kind = types()[type_].kind;
        if (kind == TypeKind::Reference || kind == TypeKind::Pointer) {
            auto pointer = load(address_, word);
            return pointer && *pointer ? pointer : std::nullopt;
        }
        return {};
    }
    std::string problem() const override {
        if (!problem_.empty()) {
            return problem_;
        }
        auto layout = size();
        uint8_t probe = 0;
        if (layout && *layout && !context_->memory.read(address_, &probe, 1)) {
            return "unreadable memory";
        }
        return {};
    }
};
} // namespace

std::unique_ptr<ValueSource> native_value(const mir::Module& module, mir::LayoutTable& layouts,
                                          TargetMemory& memory, mir::TypeId type,
                                          uint64_t address) {
    auto context = std::make_shared<NativeContext>(module, layouts, memory);
    return std::make_unique<NativeValue>(std::move(context), type, address, std::string{});
}
} // namespace yugo::debug
