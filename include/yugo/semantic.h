#ifndef YUGO_SEMANTIC_H
#define YUGO_SEMANTIC_H
#include "yugo/mir.h"
#include "yugo/property_memo.h"
#include "yugo/syntax.h"
#include <deque>
#include <functional>
#include <optional>
#include <span>
#include <unordered_map>
#include <unordered_set>

namespace yugo::sem {
using TypeId = Id<struct TypeTag>;
using FunctionId = Id<struct FunctionTag>;
using ParameterId = Id<struct ParameterTag>;
using ProtocolId = Id<struct ProtocolTag>;
using OpaqueResultId = Id<struct OpaqueResultTag>;
using AssociatedId = Id<struct AssociatedTag>;
using AssociatedConstantId = Id<struct AssociatedConstantTag>;
using PredicateId = Id<struct PredicateTag>;
constexpr TypeId builtin(mir::Builtin type) {
    return {static_cast<uint32_t>(type)};
}
enum class TypeKind {
    Error,
    Void,
    Bool,
    Integer,
    Float,
    String,
    Record,
    Tuple,
    Enum,
    Array,
    Pointer,
    Reference,
    Function,
    Owner,
    Guard,
    Span,
    ManualStorage,
    Char,
    Dynamic,
    Parameter,
    TypeValue,
    Cell,
    Never,
    // An effect variable's binding (EffectSetType); Collect-only, never a value's type.
    Effects
};
struct Size {
    uint64_t value = 0;
    ParameterId parameter;
    bool operator==(const Size&) const = default;
};
struct Argument {
    TypeId type;
    Size size;
    bool operator==(const Argument&) const = default;
};
using Substitution = std::unordered_map<uint32_t, Argument>;
// Size expressions are interned as synthetic parameters so type identity stays parameter
// identity. Division and remainder remain opaque; failed folds yield Invalid.
struct SizeTerm {
    int64_t coefficient = 0;
    std::vector<ParameterId> factors;
    bool operator==(const SizeTerm&) const = default;
};
enum class SizeOperator : uint8_t { Add, Subtract, Multiply, Divide, Remainder };
struct SizeExpression {
    enum class Kind : uint8_t { Sum, Divide, Remainder, Invalid } kind = Kind::Sum;
    int64_t constant = 0;
    std::vector<SizeTerm> terms; // Sum: sorted by factors, coefficients nonzero
    Size lhs, rhs;
    std::string problem;
};
struct ReflectionPermissions {
    bool read = false, mutate = false, construct = false;
    void merge(ReflectionPermissions other) {
        read |= other.read;
        mutate |= other.mutate;
        construct |= other.construct;
    }
    bool contains(ReflectionPermissions other) const {
        return (!other.read || read) && (!other.mutate || mutate) &&
               (!other.construct || construct);
    }
};
inline ReflectionPermissions reflection_marker(std::string_view name) {
    return {name == "Reflectable" || name == "ReflectMutable" || name == "ReflectConstructible",
            name == "ReflectMutable", name == "ReflectConstructible"};
}
struct GenericParameter {
    NodeId syntax;
    Atom name;
    std::string display_name;
    bool size = false;
    // `const name: Bool` on a function: a size parameter whose value is 0 or 1. It is passed
    // explicitly, reads as a Bool constant in the body, and is never a length or extent.
    bool boolean = false;
    bool unsized = false;
    // `?Sized & Thin`: possibly unsized, but never dynamic, so a raw pointer to it is one
    // address. Arguments are sized types, Void or C pointer-only records (opaque handles).
    bool thin = false;
    bool maybe_scoped = false;
    // `?Movable`: instances may be immovable, so the body never moves a value of it.
    bool maybe_immovable = false;
    bool iterator_state = false;
    bool readonly_views = false;
    // A bound-less `?Owned`: instantiated with owned values or Copyable read-only views
    // (heap_view_shape), never guards, callables or exclusive views.
    bool view_only = false;
    // `?Storable`: any value, including exclusive views, Locals and aggregates of them, which
    // owners and containers cannot store. Implies maybe_scoped; function parameters only.
    bool any_scoped = false;
    TypeId callable;
    TypeId type;
    bool copyable = false;
    bool const_value = false;
    bool bitwise_copyable = false;
    bool send = false, sync = false;
    bool atomic_value = false, atomic_integer = false;
    bool integer_bits = false;
    bool floating_bits = false;
    bool zero_valid = false, any_bits_valid = false;
    ReflectionPermissions reflection;
    std::vector<ProtocolId> protocols;
    // Projections are opaque parameter archetypes, never public generic slots.
    TypeId projection_base;
    Atom projection_name;
    std::vector<AssociatedId> associated_origins;
    // Declaration-local equality representative. Never set by call inference.
    TypeId equivalent;
    NodeId equality_origin;
    bool binding_placeholder = false;
    uint32_t projection_epoch = 0;
    uint32_t projection_depth = 0;
    uint32_t bound_revision = 0, projection_base_revision = 0;
    uint32_t expression = 0;
    // A rigid constant projection used as a size, never an inference variable.
    TypeId constant_owner;
    Atom constant_name;
    // Handler parameters are bound by Collect, never by inference or explicit type arguments.
    ProtocolId evidence;
    // Effect rows are inferred from callbacks, never supplied as explicit type arguments.
    bool effect_row = false;
    // Extent brands name no values and must be erased before MIR.
    bool brand = false;
    // A rigid result application, never a formal argument or an equality variable.
    OpaqueResultId opaque;
};
struct OpaqueResult {
    NodeId syntax;
    std::string producer, symbol;
    std::vector<ParameterId> formals;
    GenericParameter bounds;
    struct Binding {
        Atom member;
        std::string name;
        NodeId syntax;
        TypeId type;
    };
    std::vector<Binding> bindings;
    // Written by body checking only. Never participates in public normalization.
    TypeId implementation;
    NodeId first_return;
    bool failed = false;
};
struct TypeConstraint {
    NodeId syntax;
    TypeId lhs, rhs;
    ParameterId bound;
    PredicateId predicate = {};
    Substitution environment = {};
};
struct ConstraintError : std::runtime_error {
    NodeId syntax;
    std::vector<NodeId> related;
    ConstraintError(NodeId syntax, std::string message, std::vector<NodeId> related = {})
        : std::runtime_error(std::move(message)), syntax(syntax), related(std::move(related)) {}
};
struct AssociatedType {
    NodeId syntax;
    Atom name;
    ProtocolId protocol;
    GenericParameter bounds;
};
struct AssociatedBinding {
    NodeId syntax;
    TypeId type;
};
struct AssociatedConstant {
    NodeId syntax;
    Atom name;
    ProtocolId protocol;
};
struct ConstantProjection {
    TypeId owner;
    Atom name;
    NodeId declaration;
};
struct DynamicType {
    ProtocolId protocol;
    std::string protocol_name;
    std::vector<std::pair<Atom, TypeId>> bindings;
    bool send = false, sync = false;
    bool copyable = false, bitwise_copyable = false;
    TypeId callable_signature = {};
    cfg::CallMode call_mode = cfg::CallMode::None;
};
struct Field {
    std::string name;
    TypeId type;
    bool mutable_field = false;
    SourceSpan span;
    // Declaration-owned default syntax, preserved by type substitution; never part of MIR.
    NodeId initializer = {};
    cfg::CFieldLayout c_layout = {};
};
enum class MetadataKind : uint8_t { None, Field, Case, Attribute };
enum class ColumnStorage : uint8_t { None, Owned, Local };

struct RecordType {
    std::vector<Field> fields;
    MetadataKind metadata = MetadataKind::None;
    // Immovable types must also be noncopyable.
    bool noncopyable = false, immovable = false;
    bool repr_c = false, union_layout = false;
    // `@repr(ordered)`: the struct's fields stay in declaration order, each at its alignment,
    // with no C-compatibility requirement (also sets declaration_order).
    bool repr_ordered = false;
    bool declaration_order = false;
    cfg::CRecordLayout c_layout = {};
    FunctionId destructor;
    bool declared_destructor = false;
    std::vector<TypeId> drop_condition;
    bool scoped = false;
    // Iterator states may own fields as well as borrowed descriptors. A reference to
    // their storage retains both, so a scoped next() result lends the whole state.
    bool iterator_state = false;
    FunctionId closure;
    TypeId callable;
    // Passing gpu.Batch by reference checks accompanying views as sinks (E0610),
    // although the call never stores those views.
    bool deferred_sink = false;
    bool simd = false;
    bool transparent = false, packed = false;
    uint32_t alignment = 0;
    bool zero_valid = false, any_bits_valid = false;
    bool matrix = false;
    bool group_block = false;
    // Semantic rows become physical columns; only checked indexing and core constructors
    // may access the rows field.
    bool columns = false;
    ColumnStorage column_storage = ColumnStorage::None;
    bool growable_columns() const {
        return column_storage != ColumnStorage::None;
    }
    uint8_t column_view = 0;
    bool columnar = false;
    // An async function's frame. Fields are its parameters as held (borrowed ones as
    // views); they decide scopedness. Resident types (known after body analysis)
    // add every local kept across a suspension, for Send/Sync only.
    FunctionId coroutine;
    std::vector<TypeId> resident;
    bool summarized = false;
};
struct Variant {
    std::string name;
    TypeId payload;
    SourceSpan span;
    bool conversion = false;
    // Empty for positional cases; otherwise one declaration label per payload slot.
    // Payload tuple types remain shared and never carry these names.
    std::vector<std::string> payload_labels = {};
    std::vector<SourceSpan> payload_label_spans = {};
};
struct EnumType {
    std::vector<Variant> variants;
    mir::EnumFamily family = mir::EnumFamily::User;
    bool noncopyable = false;
    bool scoped = false;
    TypeId representation = {};
    std::vector<uint64_t> raw_values = {};
};
struct ArrayType {
    TypeId element;
    Size count;
};
struct PointerType {
    TypeId element;
    bool writable = false;
    bool volatile_access = false;
    // `Local<T>`: an exclusive reference that owns its payload's destruction (never its
    // storage). Only with a writable Reference.
    bool owning = false;
};
struct EffectSetType {
    std::vector<TypeId> handlers;
    std::vector<mir::Convention> conventions;
    TypeId row;
    bool operator==(const EffectSetType&) const = default;
};
using ManualStorageType = cfg::ManualStorageType<TypeId>;
using FunctionType = cfg::FunctionType<TypeId>;
using cfg::OwnerKind;
using OwnerType = cfg::OwnerType<TypeId>;
// A branded span has exactly its extent's count; brands must be erased before MIR.
struct SpanType {
    TypeId element;
    bool writable = false;
    TypeId brand = {};
};
using cfg::GuardKind;
using GuardType = cfg::GuardType<TypeId>;
using CellType = cfg::CellType<TypeId>;
struct Type {
    TypeKind kind = TypeKind::Error;
    // Continue-mode recovery: this nominal's header (fields, cases, conformances)
    // failed or its syntax was recovered, so it may be incomplete; checks stay silent
    // about members, fields and cases it may be missing.
    bool poisoned = false;
    std::string name = "<error>";
    std::variant<std::monostate, mir::ScalarType, RecordType, EnumType, ArrayType, PointerType,
                 ParameterId, FunctionType, OwnerType, SpanType, GuardType, ManualStorageType,
                 DynamicType, CellType, EffectSetType>
        data;
    NodeId declaration;
    SourceSpan origin;
    std::vector<ParameterId> parameters;
    std::vector<ProtocolId> protocols;
    ReflectionPermissions reflection;
    std::unordered_map<uint32_t, AssociatedBinding> associated;
    std::vector<TypeConstraint> constraints;
    // An application preserves its definition and arguments. Fields are substituted
    // lazily after all definitions have been collected, without replaying syntax.
    TypeId definition;
    std::vector<Argument> arguments;
    bool complete = true;
    Type() = default;
    template <class Data>
    Type(TypeKind kind, std::string name, Data data)
        : kind(kind), name(std::move(name)), data(std::move(data)) {}
};
struct CapabilityAssertion {
    cfg::Capability capability = cfg::Capability::Send;
    bool positive = true;
    std::vector<ParameterId> parameters;
    std::vector<TypeConstraint> condition;
    NodeId syntax, extension;
};
struct ConditionalConformance {
    ProtocolId protocol;
    std::vector<ParameterId> parameters;
    std::vector<TypeConstraint> condition;
    NodeId syntax, extension;
    // The condition failed to resolve (Continue mode): treated as holding, so no cascade.
    bool poisoned = false;
};
class Types {
    IntegerWidths integers_;
    using PropertyMemo = yugo::PropertyMemo;
    bool copyable_impl(TypeId id, unsigned depth, PropertyMemo& memo);
    bool needs_drop_impl(TypeId id, unsigned depth, PropertyMemo& memo);
    bool scoped_impl(TypeId id, unsigned depth, PropertyMemo& memo);
    bool symbolic_impl(TypeId id, unsigned depth, PropertyMemo& memo);
    std::deque<Type> types_;
    // The first type of each name that is not an application or a parameter (named()): a
    // linear search made declaring many types quadratic.
    std::unordered_map<std::string, TypeId> names_;
    std::unordered_map<std::string, TypeId> constructed_;
    std::deque<GenericParameter> parameters_{GenericParameter{}};
    std::deque<OpaqueResult> results_{OpaqueResult{}};
    std::unordered_map<uint32_t, TypeId> representations_;
    std::deque<SizeExpression> expressions_{SizeExpression{}};
    std::unordered_map<std::string, ParameterId> interned_sizes_;
    struct ConstantSize {
        NodeId syntax;
        Substitution environment;
    };
    std::unordered_map<uint32_t, ConstantSize> constant_sizes_;

    bool invalid_sizes_ = false;
    size_t projection_entries_ = 0;
    std::unordered_map<std::string, TypeId> normalized_;
    Substitution brands_;
    std::unordered_map<uint32_t, TypeId> erased_;
    std::unordered_map<uint64_t, bool> conditional_answers_;
    std::unordered_set<uint64_t> conditional_pending_;
    // movable(): 0 unknown, 1 movable, 2 not, by type id once constraints are complete.
    std::vector<uint8_t> movable_cache_;
    TypeId substitute_impl(TypeId type, const Substitution& substitutions, unsigned depth);
    void expand(TypeId id);
    TypeId add(Type type);
    std::string argument_key(const Argument& argument) const;
    SizeExpression sum_of(Size size) const;
    Size finish(SizeExpression sum);
    Size intern(SizeExpression expression);
    Size invalid_size(std::string problem);
    std::string size_text(Size size, int context) const;
    Size substitute_size(Size size, const Substitution& substitutions, unsigned depth);

  public:
    std::vector<AssociatedType> associated_types{AssociatedType{}};
    std::vector<AssociatedConstant> associated_constants{AssociatedConstant{}};
    std::unordered_map<uint32_t, std::vector<AssociatedConstantId>> protocol_constants;
    // Collect supplies concrete values. Symbolic identities and substitution stay here.
    std::function<Size(TypeId, Atom, NodeId)> constant_size_resolver;
    std::function<bool(const TypeConstraint&, const Substitution&)> predicate_resolver;
    std::vector<TypeConstraint> predicate_assumptions;
    TypeConstraint substitute_constraint(TypeConstraint constraint, const Substitution& scope);
    Size constant_size(TypeId owner, Atom name, NodeId origin);
    std::function<Size(NodeId, const Substitution&)> constant_extent_resolver;
    Size constant_extent(NodeId syntax, const Substitution& environment, std::string key);
    bool constant_extent(ParameterId id) const {
        return constant_sizes_.contains(id.value);
    }

    std::unordered_map<uint32_t, std::vector<AssociatedId>> protocol_associated;
    std::unordered_map<uint32_t, std::vector<TypeConstraint>> protocol_constraints;
    std::unordered_map<uint32_t, TypeId> protocol_self;
    // Protocols explicitly admitting readonly scoped implementations. This is an
    // eligibility rule, not Copyable or a captured-referent return guarantee.
    std::unordered_set<uint32_t> scoped_protocols;
    bool scoped_protocol_parameter(TypeId type) const {
        if (!valid(type) || (*this)[type].kind != TypeKind::Parameter) {
            return false;
        }
        const auto& generic = parameter(std::get<ParameterId>((*this)[type].data));
        return generic.maybe_scoped &&
               std::any_of(generic.protocols.begin(), generic.protocols.end(), [&](auto protocol) {
                   return scoped_protocols.contains(protocol.value);
               });
    }
    std::unordered_map<uint32_t, std::vector<ProtocolId>> protocol_closure;
    uint32_t protocol_epoch = 1;
    bool constraints_complete = false;
    void invalidate_normalization() {
        normalized_.clear();
        conditional_answers_.clear();
        movable_cache_.clear();
    }
    explicit Types(IntegerWidths integers = {});
    IntegerWidths integer_widths() const {
        return integers_;
    }
    TypeId type_value_type();
    Type& operator[](TypeId id) {
        return types_.at(id.value);
    }
    const Type& operator[](TypeId id) const {
        return types_.at(id.value);
    }
    bool valid(TypeId id) const {
        return id.value > 0 && id.value < types_.size();
    }
    size_t size() const {
        return types_.size();
    }
    TypeId named(std::string_view name) const;
    TypeId record(std::string name);
    TypeId enumeration(std::string name, mir::EnumFamily family = mir::EnumFamily::User);
    TypeId tuple(const std::vector<TypeId>& elements);
    TypeId optional(TypeId element);
    TypeId result(TypeId value, TypeId error);
    TypeId array(TypeId element, Size count);
    TypeId array(TypeId element, uint64_t count) {
        return array(element, Size{count, {}});
    }
    TypeId pointer(TypeId element, bool writable, bool reference = false,
                   bool volatile_access = false, bool owning = false);
    TypeId function(FunctionType signature);
    TypeId dynamic(DynamicType data);
    TypeId callable(TypeId type);
    bool satisfies_callable(TypeId type, TypeId contract);
    const DynamicType& dynamic(TypeId id) const {
        return std::get<DynamicType>((*this)[id].data);
    }
    bool sized(TypeId id);
    bool movable(TypeId id);
    TypeId owner(OwnerKind kind, TypeId element = sem::builtin(mir::Builtin::Void));
    TypeId guard(GuardKind kind, TypeId element);
    GuardType guard(TypeId id) const {
        return std::get<GuardType>((*this)[id].data);
    }
    TypeId manual_storage(TypeId element, bool initialized);
    ManualStorageType manual_storage(TypeId id) const {
        return std::get<ManualStorageType>((*this)[id].data);
    }
    TypeId cell(TypeId element, bool atomic);
    CellType cell(TypeId id) const {
        return std::get<CellType>((*this)[id].data);
    }
    bool atomic_value(TypeId id) const;
    bool atomic_integer(TypeId id) const;
    bool integer_bits(TypeId id);
    std::vector<ProtocolId> integer_protocols;
    bool floating_bits(TypeId id);
    std::vector<ProtocolId> floating_protocols;
    std::vector<ProtocolId> structural_protocols;
    bool structural_protocol(ProtocolId protocol) const;
    // Tuples, fixed arrays, Optional and Result conform to the structural protocols
    // exactly when their components (elements, element, payloads) do.
    bool structural(TypeId type) const;
    std::vector<TypeId> structural_components(TypeId type);
    // Conformances declared by constrained extensions, by definition: they hold for an
    // application whose arguments satisfy the condition (`applies`). They are never in
    // Type::protocols, so readers that ignore them stay conservative.
    std::unordered_map<uint32_t, std::vector<ConditionalConformance>> conditional;
    std::unordered_map<uint32_t, std::vector<CapabilityAssertion>> capability_assertions;
    std::optional<cfg::AssertedCapability<TypeId>> asserted_capability(TypeId id,
                                                                       cfg::Capability capability);
    bool applies(const ConditionalConformance& entry, TypeId application);
    bool conditionally_conforms(TypeId type, ProtocolId protocol);
    ProtocolId view_iterator_protocol;
    ProtocolId contiguous_iterable_protocol;
    bool view_iterator(TypeId type) {
        return view_iterator_protocol && conforms(type, view_iterator_protocol);
    }
    bool readonly_views_parameter(TypeId id) const {
        return (*this)[id].kind == TypeKind::Parameter &&
               parameter(std::get<ParameterId>((*this)[id].data)).readonly_views;
    }
    std::vector<ProtocolId> protocols_of(TypeId type);
    TypeId structural_failure(TypeId composite, ProtocolId protocol);
    TypeId span(TypeId element, bool writable, TypeId brand = {});
    SpanType span(TypeId id) const {
        return std::get<SpanType>((*this)[id].data);
    }
    bool brand(TypeId id) const {
        return valid(id) && (*this)[id].kind == TypeKind::Parameter &&
               parameter(std::get<ParameterId>((*this)[id].data)).brand;
    }
    bool has_brands() const {
        return !brands_.empty();
    }
    // `type` with every brand replaced by `()`: brands decide no layout, witness or check
    // (the in-range marks are fixed while Collect checks), so one MIR type and one instance
    // serve every extent. Identity for types without brands.
    TypeId erase_brands(TypeId type);
    Argument erase_brands(Argument argument) {
        if (argument.type) {
            argument.type = erase_brands(argument.type);
        }
        return argument;
    }
    void brands_of(TypeId type, std::vector<ParameterId>& out, unsigned depth = 0) const;
    OwnerType owner(TypeId id) const {
        return std::get<OwnerType>((*this)[id].data);
    }
    const FunctionType& function(TypeId id) const {
        return std::get<FunctionType>((*this)[id].data);
    }
    TypeId effect_set(EffectSetType set);
    const EffectSetType& effect_set(TypeId id) const {
        return std::get<EffectSetType>((*this)[id].data);
    }
    bool effect_row(TypeId id) const {
        return valid(id) && (*this)[id].kind == TypeKind::Parameter &&
               parameter(std::get<ParameterId>((*this)[id].data)).effect_row;
    }
    ParameterId parameter(GenericParameter parameter, std::string name);
    OpaqueResultId opaque_id(TypeId id) const {
        if (!valid(id) || (*this)[id].kind != TypeKind::Parameter) {
            return {};
        }
        return parameter(std::get<ParameterId>((*this)[id].data)).opaque;
    }
    OpaqueResult& opaque(OpaqueResultId id) {
        return results_.at(id.value);
    }
    const OpaqueResult& opaque(OpaqueResultId id) const {
        return results_.at(id.value);
    }
    TypeId declare_opaque(OpaqueResult result);
    TypeId apply_opaque(OpaqueResultId id, std::vector<Argument> arguments, unsigned depth);
    // Only executable representation and dispatch selection may open the result.
    TypeId representation(TypeId type, unsigned depth = 0);
    bool contains_opaque(TypeId type, bool inline_only = false);
    GenericParameter& parameter(ParameterId id) {
        return parameters_.at(id.value);
    }
    const GenericParameter& parameter(ParameterId id) const {
        return parameters_.at(id.value);
    }
    TypeId apply(TypeId definition, std::vector<Argument> arguments);
    Size size_operation(SizeOperator op, Size lhs, Size rhs);
    // Sums for resolving source arithmetic: `+ - *` combine sums that may pass below zero;
    // size_of_sum checks the whole result (an invalid size when negative).
    SizeExpression size_sum(Size size) const {
        return sum_of(size);
    }
    bool combine_sums(SizeOperator op, const SizeExpression& lhs, const SizeExpression& rhs,
                      SizeExpression& out, std::string& problem) const;
    Size size_of_sum(SizeExpression sum) {
        return finish(std::move(sum));
    }
    const SizeExpression* size_expression(ParameterId id) const {
        auto index = parameter(id).expression;
        return index ? &expressions_.at(index) : nullptr;
    }
    std::string invalid_problem(Size size) const;
    // Whether any size has failed to fold: until one has, no type holds an invalid size and
    // callers skip invalid_size's walk.
    bool invalid_sizes() const {
        return invalid_sizes_;
    }
    std::string invalid_size(TypeId type, unsigned depth = 0) const;
    void size_parameters(Size size, std::vector<ParameterId>& out) const;
    std::string size_name(Size size) const {
        return size_text(size, 0);
    }
    TypeId projection(TypeId base, Atom member, std::string_view spelling, unsigned depth = 0);
    std::vector<AssociatedId> associated_members(TypeId base, Atom member) const;
    void assume(const std::vector<TypeConstraint>& constraints);
    bool holds(const TypeConstraint& constraint, const Substitution& substitutions = {});
    bool conforms(TypeId type, ProtocolId protocol);
    TypeId substitute(TypeId type, const Substitution& substitutions, unsigned depth = 0);
    Argument substitute(Argument argument, const Substitution& substitutions, unsigned depth = 0);
    Substitution environment(TypeId type) const;
    bool symbolic(TypeId type, unsigned depth = 0);
    bool integer(TypeId id) const;
    bool floating(TypeId id) const;
    bool scalar(TypeId id) const;
    ReflectionPermissions reflection_permissions(TypeId id);
    bool copyable(TypeId id, unsigned depth = 0);
    bool bitwise_copyable(TypeId id);
    bool zero_valid(TypeId id);
    bool any_bits_valid(TypeId id);
    bool const_value(TypeId id);
    bool sendable(TypeId id);
    bool shareable(TypeId id);
    // Why `id` lacks `capability`: at most `limit` failing leaves, each with the fields
    // that reach it. Empty when the capability holds.
    cfg::CapabilityExplanation<TypeId> explain_capability(TypeId id, cfg::Capability capability,
                                                          size_t limit);
    bool needs_drop(TypeId id, unsigned depth = 0);
    bool scoped(TypeId id, unsigned depth = 0);
    bool maybe_scoped_parameter(TypeId id) const {
        return valid(id) && (*this)[id].kind == TypeKind::Parameter &&
               parameter(std::get<ParameterId>((*this)[id].data)).maybe_scoped;
    }
    bool any_scoped_parameter(TypeId id) const {
        return valid(id) && (*this)[id].kind == TypeKind::Parameter &&
               parameter(std::get<ParameterId>((*this)[id].data)).any_scoped;
    }
    bool view_only_parameter(TypeId id) const {
        return valid(id) && (*this)[id].kind == TypeKind::Parameter &&
               parameter(std::get<ParameterId>((*this)[id].data)).view_only;
    }
    bool iterator_parameter(TypeId id) const {
        return (*this)[id].kind == TypeKind::Parameter &&
               parameter(std::get<ParameterId>((*this)[id].data)).iterator_state;
    }
    mir::ScalarType numeric(TypeId id) const;
    RecordType& record(TypeId id) {
        expand(id);
        auto& result = std::get<RecordType>((*this)[id].data);
        if ((*this)[id].definition) {
            result.destructor = record((*this)[id].definition).destructor;
            if (result.coroutine && !result.summarized) {
                refresh_frame(id);
            }
        }
        return result;
    }
    // Substitutes a generic frame's resident summary into an application expanded
    // before the summary existed.
    void refresh_frame(TypeId id);
    bool pending_frame(TypeId id);
    uint32_t unsummarized_frames = 0;
    EnumType& enumeration(TypeId id) {
        expand(id);
        return std::get<EnumType>((*this)[id].data);
    }
    PointerType pointer(TypeId id) const {
        return std::get<PointerType>((*this)[id].data);
    }
    ArrayType array(TypeId id) const {
        return std::get<ArrayType>((*this)[id].data);
    }
};
struct Local {
    Atom name;
    TypeId type;
    SourceSpan span;
    bool mutable_local = false;
    mir::Convention convention = mir::Convention::Owned;
    bool parameter = false;
    bool single_initialization = false;
    bool deferred = false;
    bool used = false;
    bool written = false;
    uint32_t group = 0;
};
struct Parameter {
    std::string name, label;
    TypeId type;
    mir::Convention convention = mir::Convention::Owned;
};
enum class Primitive {
    None,
    Raw,
    SystemAllocator,
    AllocatorCreate,
    TryShared,
    TryUnique,
    Downgrade,
    Upgrade,
    ShareUnique,
    TakeUnique,
    // The same operations on the atomic family (`sync.Shared`, `sync.Weak`).
    AtomicTryShared,
    AtomicDowngrade,
    AtomicUpgrade,
    AtomicShareUnique,
    AtomicTakeUnique,
    Trap,
    TrapBytes,
    ReadSpan,
    WriteSpan,
    SplitWrite,
    ReadOnly,
    StorageAllocate,
    StorageAllocateZeroed,
    StorageCount,
    StorageCapacity,
    StorageAllocator,
    StorageAppend,
    StoragePop,
    StoragePopFront,
    StorageMove,
    StorageTruncate,
    StorageRead,
    StorageWrite,
    StorageAppendBytes,
    StorageExtendUninit,
    ArenaCreate,
    ArenaAllocator,
    ArenaReset,
    TryKutu,
    TryMutex,
    TryReadKutu,
    TryWriteKutu,
    TryLockMutex,
    LockMutex,
    ThreadSpawn,
    ThreadJoin,
    ThreadSpawnScoped,
    ThreadJoinScoped,
    GpuSubmit,
    GpuPendingHandle
};
inline bool diverging_primitive(Primitive primitive) {
    return primitive == Primitive::Trap || primitive == Primitive::TrapBytes;
}
struct Function {
    NodeId syntax;
    OpaqueResultId opaque_result;
    // Continue-mode recovery: the signature failed (parameters or result may be null),
    // so the body is not checked and calls to it skip label and arity checks.
    bool poisoned = false;
    // The body check reported or silenced an error, or its syntax was recovered: the
    // body is not analyzed further (availability, borrows, MIR).
    bool body_errors = false;
    Atom name;
    std::string qualified_name, symbol;
    SourceSpan span;
    TypeId result = sem::builtin(mir::Builtin::Void);
    TypeId owner;
    std::vector<Parameter> parameters;
    std::vector<ParameterId> generics;
    std::vector<TypeConstraint> constraints;
    bool external = false, exported = false, unsafe = false;
    bool variadic = false;
    bool stdcall = false;
    bool traced = false;
    bool must_use = false;
    bool gpu_entry = false;
    // A backend-specific helper. Inactive variants retain their signature only.
    bool gpu_target = false;
    CpuFeatures cpu_features;
    bool naked = false;
    cfg::Placement placement;
    cfg::InlinePolicy inline_policy = cfg::InlinePolicy::Default;
    bool cold = false;
    bool no_trap = false, no_alloc = false;
    bool allocates = false;
    // The written group body is checked only; analysis and lowering use its expansion.
    FunctionId group_expansion;
    // `@reference(f)`: a portable function with the same signature as this one, whose body
    // uses assembly. While `reference_active`, every request for this function is served by
    // the reference (the target has no asm blocks, or the build asked for references).
    // `unbuilt` also holds when this body cannot be built for the target at all: it is then
    // not checked, analysed or lowered.
    FunctionId reference;
    bool reference_active = false, unbuilt = false;
    // A core function the compiler bound as a builtin type's conformance (numeric, format,
    // comparison, hashing): lowered when a conformance use requests it, not as a root.
    bool builtin_witness = false;
    // Made for the whole program (a test build's runner: `main$tests`, its switches and the
    // `$report` wrappers): its code depends on every registered test, so it belongs to the
    // program unit, not to the module whose span it carries.
    bool program_wide = false;
    cfg::DeviceBuiltin device_builtin = cfg::DeviceBuiltin::None;
    bool defaults = false;
    // A module's initializer: the globals it publishes, in file and declaration order.
    // Empty for ordinary functions. Its default effect handlers live for this group only.
    std::vector<cfg::GlobalId> initialized_globals;
    bool global_initializer() const {
        return !initialized_globals.empty();
    }
    bool enum_bits = false;
    // Staged templates have checked ordinary types but no complete body CFG.
    bool staged = false, body_checked = false, has_static_regions = false;
    bool dependent_metadata = false;
    bool const_function = false, type_function = false, body_checking = false;
    FunctionId expansion_origin;
    ProtocolId requirement;
    // Requirements stay signature-only. Defaults have a separate checked body,
    // so a requirement call cannot borrow proofs from an overridable implementation.
    FunctionId default_implementation;
    ProtocolId default_owner;
    NodeId extension;
    Primitive primitive = Primitive::None;
    cfg::RawOp raw_primitive = cfg::RawOp::None;
    cfg::BorrowContract borrow_contract;
    bool disjoint_result = false;
    bool iterator_next = false;
    std::vector<Local> locals{Local{}};
    std::unordered_map<uint32_t, uint32_t> bindings;
    std::vector<NodeId> calls;
    std::vector<NodeId> dynamic_conversions;
    std::vector<NodeId> callable_calls;
    bool closure = false;
    NodeId callback_call;
    bool thin_closure = false;
    cfg::CallMode closure_mode() const {
        if (!closure || thin_closure || parameters.empty()) {
            return cfg::CallMode::Read;
        }
        auto convention = parameters.front().convention;
        return convention == mir::Convention::Owned   ? cfg::CallMode::Consuming
               : convention == mir::Convention::Inout ? cfg::CallMode::Mutating
                                                      : cfg::CallMode::Read;
    }
    bool mutates_captures() const {
        return inline_handler
                   ? !parameters.empty() && parameters.front().convention == mir::Convention::Inout
                   : closure_mode() == cfg::CallMode::Mutating;
    }
    TypeId lexical_self;
    NodeId inline_handler;
    std::vector<uint32_t> capture_locals;
    std::vector<bool> captures_used;
    struct OuterBinding {
        SourceSpan span;
        TypeId type;
        bool mutable_binding = false;
    };
    std::unordered_map<uint32_t, OuterBinding> outer_bindings;
    bool async = false;
    bool generator = false;
    bool yielding = false;
    bool requesting = false;
    ProtocolId requests;
    std::vector<TypeId> request_bindings;
    TypeId request, answer;
    TypeId output;
    TypeId element;
    TypeId frame;
    FunctionId polls;
    bool coroutine() const {
        return async || generator || yielding || requesting;
    }
    cfg::CoroutineKind coroutine_kind() const {
        using Kind = cfg::CoroutineKind;
        return static_cast<Kind>(
            (async ? uint8_t(Kind::Awaits) : 0) | (yields() ? uint8_t(Kind::Yields) : 0) |
            (generator ? 0 : uint8_t(Kind::Returns)) | (requesting ? uint8_t(Kind::Requests) : 0));
    }
    bool yields() const {
        return generator || yielding;
    }
    // Evidence follows declared parameters in qualified-name order. Row variables follow
    // fixed effects and expand to one handler per bound effect at instantiation.
    struct Evidence {
        ProtocolId effect;
        TypeId type;
        mir::Convention convention = mir::Convention::Borrowing;
        NodeId syntax;
        uint32_t local = 0;
        ParameterId row = {};
        bool owned = false;
        // Region evidence has no hidden generic and must stay first, keeping from-region input
        // indexes stable.
        bool region = false;
    };
    std::vector<Evidence> evidence;
    uint32_t hidden_generics = 0;
    struct CapturedEvidence {
        ProtocolId effect;
        TypeId handler;
        uint32_t field = 0;
        bool writable = false;
        bool region = false;
    };
    std::vector<CapturedEvidence> captured_evidence;
    bool root = false;
    struct RootHandler {
        ProtocolId effect;
        uint32_t local = 0;
        NodeId call;
    };
    std::vector<RootHandler> root_handlers;
    size_t declared_generics() const {
        return generics.size() - hidden_generics;
    }
};
// Resolve the one conditional contract admitted by ViewIterator. Ordinary helpers
// use their frozen declaration even when substitutions supply stronger arguments.
inline cfg::BorrowContract effective_borrow_contract(Types& types, const Function& function,
                                                     const Substitution& substitutions = {}) {
    auto contract = function.borrow_contract;
    if (function.iterator_next && contract.contains(0) && !contract.referents_only(0) &&
        types.view_iterator(types.substitute(function.parameters[0].type, substitutions))) {
        contract.referent_sources.insert(contract.referent_sources.begin(), 0);
        std::erase(contract.lending_sources, 0);
    }
    return contract;
}
struct Test {
    FunctionId function, entry;
    NodeId attribute;
    std::string name;
    SourceSpan span;
    bool returns_result = false;
    std::optional<std::string> traps, skip;
    bool registered = false;
};
struct EntryParameter {
    enum class Kind {
        Value,
        ReadSpan,
        GridWrite,
        AtomicSpan,
        UnsafeGridWrite,
        GridChunks,
        GroupWrite,
        GroupAtomics,
        UnsafeGroupMemory,
        GroupTile,
        BlockWrite,
        Matrix,
        TextureRead
    } kind = Kind::Value;
    TypeId host, device;
    uint32_t argument = UINT32_MAX;
    uint64_t count = 0;
    ParameterId count_parameter;
    static bool group(Kind kind) {
        return kind == Kind::GroupWrite || kind == Kind::GroupAtomics ||
               kind == Kind::UnsafeGroupMemory || kind == Kind::GroupTile;
    }
};
struct Entry {
    TypeId info;
    FunctionId function;
    SourceSpan span;
    TypeId arguments, reference;
    std::vector<EntryParameter> parameters;
    uint32_t group_threads = 0;
    bool generic = false;
    cfg::EntryStage stage = cfg::EntryStage::Compute;
    TypeId stage_struct, output;
    uint32_t position = 0;
    std::vector<cfg::EntryVarying> varyings;
    bool discards = false;
};
struct Protocol {
    NodeId syntax;
    // A requirement signature or parent failed; conformances are not checked against it.
    bool poisoned = false;
    bool scoped = false;
    std::string name;
    TypeId self;
    std::vector<FunctionId> requirements;
    std::vector<ProtocolId> parents;
    std::vector<ProtocolId> closure;
    std::vector<FunctionId> inherited_requirements;
    uint32_t inheritance_depth = 1;
    std::vector<TypeConstraint> constraints;
    bool effect = false, exclusive = false;
    // Request and answer enum cases must follow requirement order.
    bool suspending = false;
    std::vector<Atom> primary;
    FunctionId default_handler;
};
enum class Resolution {
    None,
    Local,
    Capture,
    Closure,
    CallableCall,
    Global,
    Function,
    Constructor,
    Variant,
    Cast, // target 1: `T(truncating: x)`, wrapping between integer types
    Print,
    Assert,
    Drop,
    Field,
    Pointer,
    FunctionValue,
    IndirectCall,
    DynamicCall,
    DynamicErase,
    DynamicUpcast,
    Primitive,
    OwnerPayload,
    GuardPayload,
    SpanCount,
    SpanReborrow,
    SizeParameter,
    BuilderField,
    BuilderFinish,
    ReflectedCaseIndex,
    ReflectedCaseName,
    ReflectedCasePayload,
    KernelReference,
    CompileTimeQuery,
    DeferredConstant,
    AssociatedConstant,
    Await,
    Slice,
    SliceWrite,
    Operator,
    Subscript,
    // Scalar multiplication dispatches on the right operand, but still evaluates
    // the scalar left operand first.
    CommutedOperator,
    SubscriptSet,
    VectorLiteral,
    Lane,
    Swizzle,
    // A FixedColumns row is gathered by value and scattered on assignment; it is
    // never a place. A field of that row is a place in its corresponding column.
    ColumnRow,
    ColumnField,
    Lanewise,
    Evidence,
    ImplicitReturn,
    ExtentMake,
    ExtentView
};
struct EvidenceSource {
    // Expression sources are recomputed at each use and live until that statement ends.
    enum class Kind : uint8_t { Local, Place, Field, Expression } kind = Kind::Local;
    enum class Through : uint8_t { None, Reference, Owner } through = Through::None;
    uint32_t local = 0;
    NodeId place;
};
// An integer literal typed by a family-bound type parameter that some conforming
// type cannot represent; checked when the function is instantiated.
struct GenericLiteral {
    NodeId node;
    TypeId type;
    uint64_t magnitude = 0;
    bool negative = false;
    // A floating-point literal: rounded from its text per instance.
    bool floating = false;
};
struct NodeInfo {
    TypeId type;
    Resolution resolution = Resolution::None;
    uint32_t target = 0;
    bool place = false, writable = false;
    uint64_t integer = 0;
    double floating = 0;
    bool constant = false;
    // Evaluating this expression has no normal continuation; no value is produced.
    bool no_completion = false;
    bool endless_loop = false;
    NodeId receiver;
    TypeId callable_contract;
    std::vector<Argument> arguments;
};
struct PatternShape {
    // In storage order; null entries are fields ignored by a trailing rest pattern.
    std::vector<NodeId> fields;
    // Keep this whole record alive, copying bindings instead of unpacking it.
    bool preserve_owner = false;
};
struct Module {
    Types types;
    std::unordered_map<uint32_t, PatternShape> patterns;
    std::unordered_map<uint32_t, cfg::AsmBlock> asm_blocks;
    std::unordered_map<uint32_t, cfg::GpuNative> gpu_native_blocks;
    // A structured asm block has no AsmOperand syntax to lower from. Its entries run
    // parallel to its block's operands: the expression a reading operand takes its value
    // from, or the type of a writing one. `discard` drops the value an initialised register
    // ends with. Scratch operands have an empty entry.
    struct AsmSource {
        NodeId value;
        TypeId type;
        bool discard = false;
    };
    std::unordered_map<uint32_t, std::vector<AsmSource>> asm_sources;
    std::unordered_map<uint32_t, std::vector<GenericLiteral>> generic_literals;
    std::unordered_map<uint32_t, NodeId> interpolations;
    std::deque<Function> functions{Function{}};
    // The ordinary name resolves to the portable declaration. Only device
    // instantiation redirects calls to its selected implementation.
    std::unordered_map<uint32_t, FunctionId> gpu_overrides;
    std::vector<cfg::Global<TypeId>> globals{cfg::Global<TypeId>{}};
    std::vector<NodeId> global_declarations{NodeId{}};
    std::unordered_map<std::string, cfg::GlobalId> global_names;
    std::vector<FunctionId> initializers;
    std::vector<Protocol> protocols{Protocol{}};
    std::vector<NodeInfo> info;
    std::unordered_map<std::string, FunctionId> names;
    std::unordered_map<std::string, FunctionId> methods;
    std::unordered_map<uint32_t, ConstantProjection> constant_projections;
    // Indexed by nominal definition, then requirement identity. Generic bindings
    // remain symbolic until Instances substitutes the concrete Self/owner arguments.
    std::unordered_map<uint32_t, std::unordered_map<uint32_t, FunctionId>> conformances;
    std::unordered_map<uint32_t, NodeId> iteration_bodies;
    // The registers visible at an asm label that carries loop clauses, by the label's node:
    // each name with the operand (or pinned register) that holds it there.
    struct AsmLoopRegister {
        std::string name;
        uint32_t operand = 0;
        uint8_t pin = 0;
        bool vector = false;
    };
    std::unordered_map<uint32_t, std::vector<AsmLoopRegister>> asm_loop_registers;
    // Range values and fluent iteration calls retain original syntax for tooling. Their
    // checked core calls are lowered/evaluated through this bounded expansion table.
    std::unordered_map<uint32_t, NodeId> iteration_values;
    std::unordered_map<uint32_t, bool> range_slices;
    std::unordered_map<uint32_t, std::vector<NodeId>> call_slots;
    // `provide` with contextual bindings: the synthesized block it is checked and lowered as
    // (swaps, defers restoring them, then the tracked bindings and body).
    std::unordered_map<uint32_t, NodeId> provide_expansions;
    // In an expansion whose body may suspend: the synthesized defers holding
    // `$saved = T.exchange(consume $saved)`. Lowering emits them around each suspension in
    // their block, innermost first before it and outermost first on resume and cancel, so a
    // suspended frame keeps its contextual handlers and the poller gets its own back.
    std::unordered_set<uint32_t> suspension_exchanges;
    std::unordered_map<uint32_t, std::vector<EvidenceSource>> evidence;
    std::unordered_map<uint32_t, std::vector<NodeId>> evidence_arguments;
    struct RowArguments {
        std::vector<std::pair<ProtocolId, NodeId>> known;
    };
    std::unordered_map<uint32_t, RowArguments> row_arguments;
    std::unordered_map<uint32_t, std::vector<NodeId>> evidence_origins;
    std::unordered_map<uint32_t, NodeId> synthesized;
    std::unordered_map<uint32_t, NodeId> collection_literals;
    std::vector<Test> tests;
    std::vector<Entry> entries;
    TypeId kernel_thread, group_info;
    std::unordered_map<std::string, NodeId> aliases;
    std::unordered_map<uint32_t, NodeId> extensions;
    TypeId effect_object(ProtocolId effect) {
        DynamicType data;
        data.protocol = effect;
        data.protocol_name = protocols[effect.value].name;
        const auto& capabilities =
            types.parameter(std::get<ParameterId>(types[protocols[effect.value].self].data));
        data.send = capabilities.send;
        data.sync = capabilities.sync;
        data.copyable = capabilities.copyable;
        data.bitwise_copyable = capabilities.bitwise_copyable;
        return types.dynamic(std::move(data));
    }
    FunctionId witness(TypeId self, FunctionId requirement) const {
        const auto& concrete = types[self];
        auto definition = concrete.definition ? concrete.definition : self;
        if (auto bindings = conformances.find(definition.value); bindings != conformances.end()) {
            auto found = bindings->second.find(requirement.value);
            return found == bindings->second.end() ? FunctionId{} : found->second;
        }
        const auto& declared = functions[requirement.value];
        if (types.structural(self) && types.structural_protocol(declared.requirement)) {
            return declared.default_implementation;
        }
        return {};
    }
    // Witness arguments are owner parameters, requirement generics, then handlers. Associated
    // effects instead bind the witness directly to its own dynamic handlers.
    std::vector<Argument> witness_arguments(TypeId self, FunctionId requirement, FunctionId witness,
                                            const std::vector<Argument>& call) {
        const auto& declared = functions[requirement.value];
        const auto& implementation = functions[witness.value];
        auto own =
            std::min(declared.declared_generics() - 1, call.empty() ? size_t(0) : call.size() - 1);
        auto first_handler = call.empty() ? call.end() : call.begin() + 1 + own;
        std::vector<Argument> handlers(first_handler, call.end());
        if (handlers.size() < implementation.hidden_generics) {
            handlers.clear();
            for (const auto& evidence : implementation.evidence) {
                if (!evidence.row && !evidence.owned && !evidence.region) {
                    handlers.push_back({effect_object(evidence.effect), {}});
                }
            }
        }
        auto arguments = implementation.default_owner ? std::vector<Argument>{{self, {}}}
                                                      : types[self].arguments;
        if (!call.empty()) {
            arguments.insert(arguments.end(), call.begin() + 1, first_handler);
        }
        arguments.insert(arguments.end(), handlers.begin(), handlers.end());
        return arguments;
    }
    std::span<const NodeId> slots(NodeId call, std::span<const NodeId> written) const {
        auto found = call_slots.find(call.value);
        return found == call_slots.end() ? written : std::span<const NodeId>(found->second);
    }
    // Futures that are not frames are polled through core.Future.poll. Each such
    // awaited expression maps to a synthetic call node recorded in `calls`.
    std::unordered_map<uint32_t, NodeId> poll_calls;
    struct RequestRoute {
        ProtocolId effect;
        bool perform = false;
        bool forward = false;
        uint32_t operation = 0;
        EvidenceSource handler;
        std::vector<NodeId> operations;
        std::vector<TypeId> answer_frames;
    };
    std::unordered_map<uint32_t, RequestRoute> request_routes;
    TypeId poll_type, context_type;
    TypeId step_type;
    TypeId async_step_type, generator_step_type, async_generator_step_type;
    TypeId yielding_step_type;
    TypeId async_next_type;
    ProtocolId async_iterator_protocol;
    FunctionId poll_next_requirement;
    ProtocolId future_protocol;
    FunctionId poll_requirement;
    ProtocolId iterator_protocol;
    FunctionId next_requirement;
    FunctionId iterator_step_requirement;
    std::unordered_set<uint32_t> iteration_reborrows;
    // Expanded-loop indices stay below a count read once before iteration. Branded indices
    // likewise prove the bound for spans of the same extent.
    std::unordered_set<uint32_t> in_range_indexes;
    std::unordered_map<uint32_t, NodeId> extent_expansions;
    std::unordered_map<uint32_t, NodeId> scratch_expansions;
    std::unordered_map<uint32_t, bool> extent_makes;
    struct ExtentView {
        NodeId extent, argument;
        std::string text;
    };
    std::unordered_map<uint32_t, ExtentView> extent_views;
    std::unordered_set<uint32_t> branded_indexes;
    std::unordered_map<uint32_t, std::pair<NodeId, NodeId>> column_calls;
    std::unordered_map<uint32_t, std::vector<NodeId>> column_row_reads, column_row_writes;
    struct ColumnSpan {
        FunctionId accessor;
        uint32_t field;
    };
    // Concrete span access for a synthesized reference call. Its field is known in Collect.
    std::unordered_map<uint32_t, ColumnSpan> column_spans;
    struct ColumnView {
        bool writes = false;
        ColumnStorage storage = ColumnStorage::None;
        bool growable() const {
            return storage != ColumnStorage::None;
        }
    };
    std::unordered_map<uint32_t, ColumnView> column_views;
    // Borrowed growable-row loops may cache a typed column view. Canonical bodies
    // retain the row helpers; concrete lowering uses the view under the same loan.
    // Whole-row replacement disables it because a write view keeps let fields readonly.
    struct ColumnIterationView {
        NodeId binding;
        bool enabled = true;
    };
    std::unordered_map<uint32_t, ColumnIterationView> column_iteration_views;
    std::unordered_map<uint32_t, NodeId> column_iteration_bindings;
    TypeId extent_definition, index_definition;
    FunctionId main;
    // Canonical checked bodies retain symbolic parameters for diagnostics and
    // future contract verification. These are not passed to a backend.
    std::deque<cfg::Function<TypeId>> bodies{cfg::Function<TypeId>{}};
    // Substituted call signatures point to their canonical, independently
    // checked body. Result partition proofs do not depend on sampled type sizes.
    // A callable-signature prototype (a call through a callable bound) has no
    // definition: its entry names the prototype body itself; use definition_of.
    std::vector<cfg::FunctionId> body_definitions;
    // Collect already owns the checked arguments on these syntax nodes. Keep their
    // correspondence with generic call prototypes for concrete CFG consumers.
    std::unordered_map<uint32_t, NodeId> body_generic_calls;
    std::optional<FunctionId> definition_of(cfg::FunctionId body) const {
        auto definition = body_definitions.at(body.value);
        if (definition.value >= functions.size()) {
            return std::nullopt;
        }
        return FunctionId{definition.value};
    }
    struct ViewRefinement {
        FunctionId function;
        Substitution substitution;
        SourceSpan span;
    };
    std::vector<ViewRefinement> view_refinements;
    std::vector<std::vector<std::pair<cfg::LocalId, ParameterId>>> body_scalar_inputs;
};
inline std::string evidence_name(const Module& module, ProtocolId effect) {
    return "evidence." + module.protocols[effect.value].name;
}
inline std::string evidence_name(const Module& module, const Function::Evidence& evidence) {
    return evidence.region ? "evidence.region" : evidence_name(module, evidence.effect);
}
struct ConcreteEvidence {
    ProtocolId effect;
    TypeId type;
    mir::Convention convention = mir::Convention::Borrowing;
    NodeId syntax;
    bool row_member = false;
    bool region = false;
};
std::vector<ConcreteEvidence> concrete_evidence(Module& module, const Function& function,
                                                const Substitution& substitutions);
TypeId step_value(Module& module, cfg::CoroutineKind kind, TypeId output, TypeId element,
                  TypeId request);
TypeId resume_slot(Module& module, cfg::CoroutineKind kind, TypeId answer);
} // namespace yugo::sem
#endif
