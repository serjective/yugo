#include "yugo/cfg/bitwise.h"
#include "yugo/cfg/capabilities.h"
#include "yugo/cfg/movable.h"
#include "yugo/cfg/places.h"
#include "yugo/cfg/sized.h"
#include "yugo/mir.h"
#include <algorithm>
#include <limits>
#include <stdexcept>

namespace yugo::mir {
Types::Types(IntegerWidths integers) : integers_(integers) {
    push({});
    push({TypeKind::Void, "Void", {}});
    push({TypeKind::Bool, "Bool", {}});
    for (bool sign : {true, false}) {
        for (uint32_t bits : {8u, 16u, 32u, 64u}) {
            push({TypeKind::Integer, std::string(sign ? "i" : "u") + std::to_string(bits),
                  ScalarType{bits, sign}});
        }
    }
    push({TypeKind::Float, "f32", ScalarType{32, true, 24}});
    push({TypeKind::Float, "f64", ScalarType{64, true, 53}});
    push({TypeKind::String, "StaticString", {}});
    push({TypeKind::String, "StaticBytes", {}});
    push({TypeKind::Char, "Char", ScalarType{32, false}});
    push({TypeKind::Float, "f16", ScalarType{16, true, 11}});
    push({TypeKind::Float, "bf16", ScalarType{16, true, 8}});
    push({TypeKind::Never, "Never", {}});
    if (types_.size() != builtin_count) {
        throw std::logic_error("builtin type registration does not match mir::Builtin");
    }
}
TypeId Types::named(std::string_view name) const {
    if (name == "Int" || name == "UInt") {
        return builtin(integer_builtin(integers_.default_bits, name == "Int"));
    }
    if (name == "isize" || name == "usize") {
        return builtin(integer_builtin(integers_.size_bits, name == "isize"));
    }
    auto found = by_name_.find(std::string(name));
    return found == by_name_.end() ? TypeId{} : TypeId{found->second.front()};
}
void Types::push(Type type) {
    auto id = static_cast<uint32_t>(types_.size());
    types_.push_back(std::move(type));
    if (id) {
        by_name_[types_.back().name].push_back(id);
    }
}
TypeId Types::matching(const std::string& name,
                       const std::function<bool(const Type&)>& same) const {
    if (auto found = by_name_.find(name); found != by_name_.end()) {
        for (auto id : found->second) {
            if (same(types_[id])) {
                return TypeId{id};
            }
        }
    }
    return {};
}
TypeId Types::record(std::string name) {
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::Record, std::move(name), RecordType{}});
    return id;
}
TypeId Types::dynamic(std::string name, DynamicType data) {
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::Dynamic, std::move(name), data});
    return id;
}
bool Types::sized(TypeId id) const {
    auto query = [](TypeId) { return true; };
    return cfg::SizedQuery<const Types, TypeId, decltype(query)>(*this, query).check(id);
}
bool Types::movable(TypeId id) const {
    auto query = [](TypeId) { return true; };
    return cfg::MovableQuery<const Types, TypeId, decltype(query)>(*this, query).check(id);
}
TypeId Types::tuple(const std::vector<TypeId>& elements) {
    std::string name = "(";
    for (size_t i = 0; i < elements.size(); ++i) {
        if (i) {
            name += ", ";
        }
        name += (*this)[elements[i]].name;
    }
    name += elements.size() == 1 ? ",)" : ")";
    if (auto previous = named(name)) {
        return previous;
    }
    RecordType data;
    for (size_t i = 0; i < elements.size(); ++i) {
        data.fields.push_back({std::to_string(i), elements[i], true, {}});
    }
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::Tuple, name, std::move(data)});
    return id;
}
TypeId Types::enumeration(std::string name, EnumFamily family) {
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::Enum, std::move(name), EnumType{{}, family}});
    return id;
}
TypeId Types::optional(TypeId element) {
    std::string name = "Optional<" + (*this)[element].name + ">";
    if (auto previous = named(name)) {
        return previous;
    }
    auto payload = tuple({element}), empty = tuple({});
    auto id = enumeration(name, EnumFamily::Optional);
    enumeration(id).variants = {{"none", empty, {}}, {"some", payload, {}}};
    return id;
}
TypeId Types::result(TypeId value, TypeId error) {
    std::string name = "Result<" + (*this)[value].name + ", " + (*this)[error].name + ">";
    if (auto previous = named(name)) {
        return previous;
    }
    auto success = tuple({value}), failure = tuple({error});
    auto id = enumeration(name, EnumFamily::Result);
    enumeration(id).variants = {{"ok", success, {}}, {"err", failure, {}}};
    return id;
}
TypeId Types::array(TypeId element, uint64_t count) {
    auto name = "[" + (*this)[element].name + "; " + std::to_string(count) + "]";
    if (auto found = matching(name, [&](const Type& type) {
            const auto* data = std::get_if<ArrayType>(&type.data);
            return type.kind == TypeKind::Array && data && data->element == element &&
                   data->count == count;
        })) {
        return found;
    }
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::Array, std::move(name), ArrayType{element, count}});
    return id;
}
TypeId Types::pointer(TypeId element, bool writable, bool reference, bool volatile_access,
                      bool owning) {
    auto kind = reference ? TypeKind::Reference : TypeKind::Pointer;
    const auto& pointee = (*this)[element];
    std::string name;
    if (reference) {
        name = std::string(owning ? "Local<" : writable ? "MutRef<" : "Ref<") + pointee.name + ">";
    } else {
        bool grouped = pointee.kind == TypeKind::Function ||
                       (!writable && (pointee.name == "mut" || pointee.name.starts_with("mut<")));
        name = std::string(writable ? "*mut " : "*") +
               (grouped ? "(" + pointee.name + ")" : pointee.name);
    }
    if (volatile_access) {
        name = std::string(writable ? "CVolatileMutablePointer<" : "CVolatilePointer<") +
               pointee.name + ">";
    }
    if (auto found = matching(name, [&](const Type& type) {
            const auto* data = std::get_if<PointerType>(&type.data);
            return type.kind == kind && data && data->element == element &&
                   data->writable == writable && data->volatile_access == volatile_access &&
                   data->owning == owning;
        })) {
        return found;
    }
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({kind, std::move(name), PointerType{element, writable, volatile_access, owning}});
    return id;
}
TypeId Types::function(FunctionType signature) {
    signature.canonicalize();
    auto name = signature.display([&](TypeId id) { return (*this)[id].name; });
    if (auto found = matching(name, [&](const Type& type) {
            const auto* data = std::get_if<FunctionType>(&type.data);
            return type.kind == TypeKind::Function && data && *data == signature;
        })) {
        return found;
    }
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::Function, std::move(name), std::move(signature)});
    return id;
}
TypeId Types::manual_storage(TypeId element, bool initialized) {
    std::string name =
        std::string(initialized ? "Manual<" : "Uninit<") + (*this)[element].name + ">";
    if (auto previous = named(name)) {
        return previous;
    }
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::ManualStorage, name, ManualStorageType{element, initialized}});
    return id;
}
TypeId Types::cell(TypeId element, bool atomic) {
    std::string name =
        std::string(atomic ? "AtomicStorage<" : "UnsafeCell<") + (*this)[element].name + ">";
    if (auto previous = named(name)) {
        return previous;
    }
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::Cell, name, CellType{element, atomic}});
    return id;
}
TypeId Types::coroutine(std::string name, CoroutineType data) {
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::Coroutine, std::move(name), std::move(data)});
    return id;
}
bool Types::atomic_value(TypeId id) const {
    return valid(id) && ((*this)[id].kind == TypeKind::Integer || id == builtin(Builtin::Bool) ||
                         (*this)[id].kind == TypeKind::Pointer);
}
TypeId Types::span(TypeId element, bool writable) {
    auto name = std::string(writable ? "WriteSpan<" : "ReadSpan<") + (*this)[element].name + ">";
    if (auto found = matching(name, [&](const Type& type) {
            const auto* data = std::get_if<SpanType>(&type.data);
            return type.kind == TypeKind::Span && data && data->element == element &&
                   data->writable == writable;
        })) {
        return found;
    }
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::Span, std::move(name), SpanType{element, writable}});
    return id;
}
TypeId Types::guard(GuardKind kind, TypeId element) {
    auto name = kind == GuardKind::GpuPending
                    ? std::string(cfg::guard_name(kind))
                    : std::string(cfg::guard_name(kind)) + "<" + (*this)[element].name + ">";
    if (auto found = matching(name, [&](const Type& type) {
            const auto* data = std::get_if<GuardType>(&type.data);
            return type.kind == TypeKind::Guard && data && data->kind == kind &&
                   data->element == element;
        })) {
        return found;
    }
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::Guard, std::move(name), GuardType{kind, element}});
    return id;
}
TypeId Types::owner(OwnerKind kind, TypeId element) {
    std::string name(cfg::owner_name(kind));
    if (cfg::owner_has_payload(kind)) {
        name += "<" + (*this)[element].name + ">";
    }
    if (auto found = matching(name, [&](const Type& type) {
            const auto* data = std::get_if<OwnerType>(&type.data);
            return type.kind == TypeKind::Owner && data && data->kind == kind &&
                   data->element == element;
        })) {
        return found;
    }
    TypeId id{static_cast<uint32_t>(types_.size())};
    push({TypeKind::Owner, std::move(name), OwnerType{kind, element}});
    return id;
}
bool Types::integer(TypeId id) const {
    return valid(id) && (*this)[id].kind == TypeKind::Integer;
}
bool Types::floating(TypeId id) const {
    return valid(id) && (*this)[id].kind == TypeKind::Float;
}
bool Types::scalar(TypeId id) const {
    return integer(id) || floating(id) || id == builtin(Builtin::Bool) ||
           id == builtin(Builtin::Char);
}
bool Types::bitwise_copyable(TypeId id) const {
    auto parameter_query = [](TypeId) { return false; };
    return cfg::BitwiseQuery<const Types, TypeId, decltype(parameter_query)>(*this, parameter_query)
        .check(id);
}
bool Types::sendable(TypeId id) const {
    auto parameter_query = [](TypeId, cfg::Capability) { return false; };
    return cfg::CapabilityQuery<const Types, TypeId, decltype(parameter_query)>(*this,
                                                                                parameter_query)
        .check(id, cfg::Capability::Send);
}
bool Types::shareable(TypeId id) const {
    auto parameter_query = [](TypeId, cfg::Capability) { return false; };
    return cfg::CapabilityQuery<const Types, TypeId, decltype(parameter_query)>(*this,
                                                                                parameter_query)
        .check(id, cfg::Capability::Sync);
}
std::optional<cfg::AssertedCapability<TypeId>>
Types::asserted_capability(TypeId id, cfg::Capability capability) const {
    auto kind = (*this)[id].kind;
    auto answer = kind == TypeKind::Record
                      ? (capability == cfg::Capability::Send ? record(id).send_answer
                                                             : record(id).sync_answer)
                  : kind == TypeKind::Enum
                      ? (capability == cfg::Capability::Send ? enumeration(id).send_answer
                                                             : enumeration(id).sync_answer)
                      : AssertedAnswer::Structural;
    if (answer == AssertedAnswer::Structural) {
        return std::nullopt;
    }
    return cfg::AssertedCapability<TypeId>{answer == AssertedAnswer::Yes, {}};
}
bool Types::copyable(TypeId id, unsigned depth) const {
    PropertyMemo memo;
    return copyable_impl(id, depth, memo);
}
bool Types::copyable_impl(TypeId id, unsigned depth, PropertyMemo& memo) const {
    if (auto found = memo.find(id.value); found != memo.end()) {
        return found->second;
    }
    memo[id.value] = {};
    auto compute = [&]() -> bool {
        if (!valid(id) || depth > 256) {
            return false;
        }
        auto kind = (*this)[id].kind;
        if (kind == TypeKind::Dynamic) {
            return dynamic(id).copyable;
        }
        if (kind == TypeKind::Guard || kind == TypeKind::ManualStorage || kind == TypeKind::Cell ||
            kind == TypeKind::Coroutine) {
            return false;
        }
        if (kind == TypeKind::Span) {
            return !span(id).writable;
        }
        if (kind == TypeKind::Owner) {
            return cfg::owner_copyable(owner(id).kind);
        }
        if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            const auto& data = record(id);
            if (data.noncopyable || data.destructor) {
                return false;
            }
            for (const auto& field : data.fields) {
                if (!copyable_impl(field.type, depth + 1, memo)) {
                    return false;
                }
            }
        }
        if (kind == TypeKind::Enum) {
            if (enumeration(id).noncopyable) {
                return false;
            }
            for (const auto& variant : enumeration(id).variants) {
                if (!copyable_impl(variant.payload, depth + 1, memo)) {
                    return false;
                }
            }
        }
        if (kind == TypeKind::Array) {
            return copyable_impl(array(id).element, depth + 1, memo);
        }
        if (kind == TypeKind::Reference) {
            return !pointer(id).writable;
        }
        return true;
    };
    auto result = compute();
    memo[id.value] = result;
    return result;
}
bool Types::needs_drop(TypeId id, unsigned depth) const {
    PropertyMemo memo;
    return needs_drop_impl(id, depth, memo);
}
bool Types::needs_drop_impl(TypeId id, unsigned depth, PropertyMemo& memo) const {
    if (auto found = memo.find(id.value); found != memo.end()) {
        return found->second;
    }
    memo[id.value] = {};
    auto compute = [&]() -> bool {
        if (!valid(id) || depth > 256) {
            return false;
        }
        auto kind = (*this)[id].kind;
        if (kind == TypeKind::Owner || kind == TypeKind::Guard || kind == TypeKind::Coroutine) {
            return true;
        }
        // A Local destroys its payload in place and frees nothing; a recursive payload still
        // in progress answers false.
        if (kind == TypeKind::Reference && pointer(id).owning) {
            return needs_drop_impl(pointer(id).element, depth + 1, memo);
        }
        if (kind == TypeKind::Cell) {
            return !cell(id).atomic && needs_drop_impl(cell(id).element, depth + 1, memo);
        }
        if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            const auto& data = record(id);
            if (data.destructor) {
                return true;
            }
            for (const auto& field : data.fields) {
                if (needs_drop_impl(field.type, depth + 1, memo)) {
                    return true;
                }
            }
        }
        if (kind == TypeKind::Enum) {
            for (const auto& variant : enumeration(id).variants) {
                if (needs_drop_impl(variant.payload, depth + 1, memo)) {
                    return true;
                }
            }
        }
        if (kind == TypeKind::Array) {
            return needs_drop_impl(array(id).element, depth + 1, memo);
        }
        return false;
    };
    auto result = compute();
    memo[id.value] = result;
    return result;
}
ScalarType Types::numeric(TypeId id) const {
    if (integer(id) || floating(id) || (valid(id) && (*this)[id].kind == TypeKind::Char)) {
        return std::get<ScalarType>((*this)[id].data);
    }
    return {1, false};
}
bool Types::scoped(TypeId id, unsigned depth) const {
    PropertyMemo memo;
    return scoped_impl(id, depth, memo);
}
bool Types::scoped_impl(TypeId id, unsigned depth, PropertyMemo& memo) const {
    if (auto found = memo.find(id.value); found != memo.end()) {
        return found->second;
    }
    memo[id.value] = {};
    auto compute = [&]() -> bool {
        if (!valid(id) || depth > 256) {
            return false;
        }
        const auto kind = (*this)[id].kind;
        if (kind == TypeKind::Reference || kind == TypeKind::Span || kind == TypeKind::Guard) {
            return true;
        }
        if (kind == TypeKind::Coroutine) {
            for (auto input : coroutine(id).inputs) {
                if (scoped_impl(input, depth + 1, memo)) {
                    return true;
                }
            }
            return false;
        }
        if (kind == TypeKind::Tuple || kind == TypeKind::Record) {
            if (record(id).scoped) {
                return true;
            }
            for (const auto& field : record(id).fields) {
                if (scoped_impl(field.type, depth + 1, memo)) {
                    return true;
                }
            }
        }
        if (kind == TypeKind::Enum) {
            if (enumeration(id).scoped) {
                return true;
            }
            for (const auto& variant : enumeration(id).variants) {
                if (scoped_impl(variant.payload, depth + 1, memo)) {
                    return true;
                }
            }
        }
        if (kind == TypeKind::Array) {
            return scoped_impl(array(id).element, depth + 1, memo);
        }
        if (kind == TypeKind::Owner) {
            auto data = owner(id);
            return cfg::owner_has_payload(data.kind) && scoped_impl(data.element, depth + 1, memo);
        }
        if (kind == TypeKind::ManualStorage) {
            return !manual_storage(id).initialized &&
                   scoped_impl(manual_storage(id).element, depth + 1, memo);
        }
        return false;
    };
    auto result = compute();
    memo[id.value] = result;
    return result;
}
std::optional<Layout> Types::payload_layout(TypeId id, const TargetInfo& target,
                                            unsigned depth) const {
    return cfg::LayoutQuery<const Types, TypeId>(*this, target.layout).payload(id, depth);
}
std::optional<Layout> Types::layout(TypeId id, const TargetInfo& target, unsigned depth) const {
    return cfg::LayoutQuery<const Types, TypeId>(*this, target.layout).layout(id, depth);
}
std::optional<uint64_t> Types::field_offset(TypeId id, size_t index,
                                            const TargetInfo& target) const {
    return cfg::LayoutQuery<const Types, TypeId>(*this, target.layout).field_offset(id, index);
}
std::optional<uint64_t> Types::payload_offset(TypeId id, const TargetInfo& target) const {
    return cfg::LayoutQuery<const Types, TypeId>(*this, target.layout).payload_offset(id);
}
std::optional<cfg::EnumShape> Types::enum_shape(TypeId id, const TargetInfo& target) const {
    return cfg::LayoutQuery<const Types, TypeId>(*this, target.layout).enum_shape(id);
}
const std::vector<uint64_t>& LayoutTable::field_offsets(TypeId id) {
    static const std::vector<uint64_t> none;
    auto placed = query_.placement(id);
    return placed ? placed->offsets : none;
}
const std::vector<uint32_t>& LayoutTable::field_order(TypeId id) {
    static const std::vector<uint32_t> none;
    auto placed = query_.placement(id);
    return placed ? placed->order : none;
}
const std::vector<uint32_t>& LayoutTable::field_positions(TypeId id) {
    static const std::vector<uint32_t> none;
    auto placed = query_.placement(id);
    return placed ? placed->positions : none;
}
TypeId place_type(const Module& module, const Function& function, const Place& place) {
    return cfg::place_type(module, function, place);
}
CPlaceAccess c_place_access(const Module& module, const Function& function, const Place& place) {
    CPlaceAccess result;
    Place prefix{place.base, {}};
    auto current = place_type(module, function, prefix);
    bool volatile_access =
        place.base.is_global() && module.globals[place.base.value].volatile_access;
    result.field.volatile_access = volatile_access;
    for (auto projection : place.projections) {
        result.field = {};
        if (projection.kind == ProjectionKind::Field) {
            const auto& record = module.types.record(current);
            result.field = record.fields[projection.field].c_layout;
            volatile_access |= result.field.volatile_access;
            if (record.c_layout.explicit_layout) {
                result.alignment = std::min(result.alignment, record.c_layout.alignment);
                auto offset = result.field.offset;
                if (offset) {
                    result.alignment = std::min<uint64_t>(result.alignment, offset & -offset);
                }
            }
        }
        if (projection.kind == ProjectionKind::Dereference) {
            volatile_access = module.types.pointer(current).volatile_access;
        }
        result.field.volatile_access = volatile_access;
        prefix.projections.push_back(projection);
        current = place_type(module, function, prefix);
        if (projection.kind == ProjectionKind::Dereference ||
            projection.kind == ProjectionKind::OwnerPayload ||
            projection.kind == ProjectionKind::GuardPayload ||
            projection.kind == ProjectionKind::SpanIndex) {
            result.alignment = UINT32_MAX;
        }
    }
    return result;
}
}
