#ifndef YUGO_MIR_H
#define YUGO_MIR_H
#include "yugo/cfg.h"
#include "yugo/cfg/borrow/limits.h"
#include "yugo/cfg/capabilities.h"
#include "yugo/cfg/entry.h"
#include "yugo/cfg/layout.h"
#include "yugo/property_memo.h"
#include "yugo/support.h"
#include "yugo/target.h"
#include <atomic>
#include <map>
#include <span>
#include <unordered_map>
#include <variant>

namespace yugo::mir {
using TypeId = Id<struct TypeTag>;
using cfg::BlockId;
using cfg::DebugScope;
using cfg::FunctionId;
using cfg::GlobalId;
using cfg::InterfaceId;
using cfg::LocalId;
using cfg::LocalOrigin;
using cfg::MethodSlot;
using cfg::ScopeId;
using cfg::WitnessId;

using yugo::TargetInfo;
enum class Builtin : uint32_t {
    Error,
    Void,
    Bool,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
    String,
    Bytes,
    Char,
    // Appended after Char to preserve existing builtin IDs.
    F16,
    BF16,
    Never
};
constexpr uint32_t builtin_count = static_cast<uint32_t>(Builtin::Never) + 1;
constexpr TypeId builtin(Builtin type) {
    return TypeId{static_cast<uint32_t>(type)};
}
constexpr Builtin integer_builtin(uint32_t bits, bool is_signed) {
    if (!IntegerWidths::supported(bits)) {
        return Builtin::Error;
    }
    return static_cast<Builtin>(static_cast<uint32_t>(is_signed ? Builtin::I8 : Builtin::U8) +
                                std::countr_zero(bits / 8));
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
    Cell,
    Coroutine,
    Never
};
struct ScalarType {
    uint32_t bits = 0;
    bool is_signed = false;
    // Floats: significand bits including the implicit one (f16 11, bf16 8, f32 24, f64 53),
    // which tells the two 16-bit formats apart; 0 for integers and Char.
    uint8_t precision = 0;
};
struct Field {
    std::string name;
    TypeId type;
    bool mutable_field = false;
    SourceSpan span;
    cfg::CFieldLayout c_layout = {};
};
enum class AssertedAnswer : uint8_t { Structural, Yes, No };
struct RecordType {
    std::vector<Field> fields;
    // Immovable types must also be noncopyable.
    bool noncopyable = false, immovable = false;
    bool repr_c = false, union_layout = false;
    bool declaration_order = false;
    // core.FixedColumns stores one array per element field. Device code rejects it
    // because it has no MSL representation (E0603).
    bool column_storage = false;
    uint8_t column_view = 0;
    cfg::CRecordLayout c_layout = {};
    FunctionId destructor;
    bool scoped = false;
    // Scoped owning state: borrowing it retains storage and captured dependencies.
    // Unlike a descriptor aggregate it may also hold noncopyable owned fields.
    bool iterator_state = false;
    bool view_iterator = false;
    bool closure = false;
    bool deferred_sink = false;
    bool simd = false;
    bool transparent = false;
    uint32_t alignment = 0;
    AssertedAnswer send_answer = AssertedAnswer::Structural;
    AssertedAnswer sync_answer = AssertedAnswer::Structural;
    cfg::TextureFormat texture = cfg::TextureFormat::None;
    cfg::MatrixRole matrix = cfg::MatrixRole::None;
};
struct Variant {
    std::string name;
    TypeId payload;
    SourceSpan span;
};
enum class EnumFamily { User, Optional, Result };
struct EnumType {
    std::vector<Variant> variants;
    EnumFamily family = EnumFamily::User;
    bool noncopyable = false;
    bool scoped = false;
    // Raw enums store raw_values[i], but Tag instructions still produce the case index.
    TypeId representation = {};
    std::vector<uint64_t> raw_values = {};
    AssertedAnswer send_answer = AssertedAnswer::Structural;
    AssertedAnswer sync_answer = AssertedAnswer::Structural;
};
struct ArrayType {
    TypeId element;
    uint64_t count = 0;
};
struct PointerType {
    TypeId element;
    bool writable = false;
    bool volatile_access = false;
    // `Local<T>`: an exclusive reference that owns its payload's destruction (never its
    // storage). Only with a writable Reference.
    bool owning = false;
};
struct DynamicType {
    InterfaceId interface;
    bool send = false, sync = false;
    bool copyable = false, bitwise_copyable = false;
};
using ManualStorageType = cfg::ManualStorageType<TypeId>;
using FunctionType = cfg::FunctionType<TypeId>;
using cfg::OwnerKind;
using OwnerType = cfg::OwnerType<TypeId>;
using SpanType = cfg::SpanType<TypeId>;
using cfg::GuardKind;
using GuardType = cfg::GuardType<TypeId>;
using CellType = cfg::CellType<TypeId>;
// An async function instance's frame. Inputs are the parameters as the frame holds
// them (borrowed parameters as views); they alone decide scopedness. Resident
// types are every frame-resident local, for Send/Sync. Layout is assigned once the
// body's residency is known; frames are noncopyable and always need drop.
struct CoroutineType {
    FunctionId body;
    std::vector<TypeId> inputs, resident;
    // Futures: the body's result and Poll<output>. Generators: Void and
    // Optional<Element>, the element being the `some` payload.
    TypeId output, poll;
    TypeId resume;
    cfg::CoroutineKind kind = cfg::CoroutineKind::Future;
    bool laid_out = false;
    uint64_t size = 0;
    uint32_t alignment = 8;
    std::vector<uint64_t> slots, flags;
};
struct Type {
    TypeKind kind = TypeKind::Error;
    std::string name = "<error>";
    std::variant<std::monostate, ScalarType, RecordType, EnumType, ArrayType, PointerType,
                 FunctionType, OwnerType, SpanType, GuardType, ManualStorageType, DynamicType,
                 CellType, CoroutineType>
        data;
};
using cfg::Layout;
class Types {
  public:
    explicit Types(IntegerWidths integers = {});
    IntegerWidths integer_widths() const {
        return integers_;
    }
    const Type& operator[](TypeId id) const {
        return types_.at(id.value);
    }
    Type& operator[](TypeId id) {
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
    TypeId tuple(const std::vector<TypeId>& elements);
    TypeId enumeration(std::string name, EnumFamily family = EnumFamily::User);
    TypeId optional(TypeId element);
    TypeId result(TypeId value, TypeId error);
    TypeId array(TypeId element, uint64_t count);
    TypeId pointer(TypeId element, bool writable, bool reference = false,
                   bool volatile_access = false, bool owning = false);
    TypeId function(FunctionType signature);
    TypeId dynamic(std::string name, DynamicType data);
    const DynamicType& dynamic(TypeId id) const {
        return std::get<DynamicType>((*this)[id].data);
    }
    TypeId dynamic_payload(TypeId id) const {
        auto kind = (*this)[id].kind;
        auto element = kind == TypeKind::Reference ? pointer(id).element
                       : kind == TypeKind::Owner   ? owner(id).element
                                                   : TypeId{};
        return valid(element) && (*this)[element].kind == TypeKind::Dynamic ? element : TypeId{};
    }
    bool sized(TypeId id) const;
    bool movable(TypeId id) const;
    TypeId owner(OwnerKind kind, TypeId element = builtin(Builtin::Void));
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
    TypeId coroutine(std::string name, CoroutineType data);
    const CoroutineType& coroutine(TypeId id) const {
        return std::get<CoroutineType>((*this)[id].data);
    }
    CoroutineType& coroutine(TypeId id) {
        return std::get<CoroutineType>((*this)[id].data);
    }
    TypeId span(TypeId element, bool writable);
    SpanType span(TypeId id) const {
        return std::get<SpanType>((*this)[id].data);
    }
    OwnerType owner(TypeId id) const {
        return std::get<OwnerType>((*this)[id].data);
    }
    const FunctionType& function(TypeId id) const {
        return std::get<FunctionType>((*this)[id].data);
    }
    bool integer(TypeId id) const;
    bool floating(TypeId id) const;
    bool scalar(TypeId id) const;
    bool copyable(TypeId id, unsigned depth = 0) const;
    bool bitwise_copyable(TypeId id) const;
    bool sendable(TypeId id) const;
    bool shareable(TypeId id) const;
    std::optional<cfg::AssertedCapability<TypeId>>
    asserted_capability(TypeId id, cfg::Capability capability) const;
    bool needs_drop(TypeId id, unsigned depth = 0) const;
    bool scoped(TypeId id, unsigned depth = 0) const;
    ScalarType numeric(TypeId id) const;
    const RecordType& record(TypeId id) const {
        return std::get<RecordType>((*this)[id].data);
    }
    RecordType& record(TypeId id) {
        return std::get<RecordType>((*this)[id].data);
    }
    cfg::TextureFormat texture_format(TypeId id) const {
        return valid(id) && (*this)[id].kind == TypeKind::Record ? record(id).texture
                                                                 : cfg::TextureFormat::None;
    }
    const EnumType& enumeration(TypeId id) const {
        return std::get<EnumType>((*this)[id].data);
    }
    EnumType& enumeration(TypeId id) {
        return std::get<EnumType>((*this)[id].data);
    }
    std::optional<Layout> payload_layout(TypeId id, const TargetInfo& target,
                                         unsigned depth = 0) const;
    PointerType pointer(TypeId id) const {
        return std::get<PointerType>((*this)[id].data);
    }
    ArrayType array(TypeId id) const {
        return std::get<ArrayType>((*this)[id].data);
    }
    std::optional<Layout> layout(TypeId id, const TargetInfo& target, unsigned depth = 0) const;
    std::optional<uint64_t> field_offset(TypeId id, size_t index, const TargetInfo& target) const;
    std::optional<uint64_t> payload_offset(TypeId id, const TargetInfo& target) const;
    std::optional<cfg::EnumShape> enum_shape(TypeId id, const TargetInfo& target) const;

  private:
    IntegerWidths integers_;
    using PropertyMemo = yugo::PropertyMemo;
    bool copyable_impl(TypeId id, unsigned depth, PropertyMemo& memo) const;
    bool needs_drop_impl(TypeId id, unsigned depth, PropertyMemo& memo) const;
    bool scoped_impl(TypeId id, unsigned depth, PropertyMemo& memo) const;
    std::vector<Type> types_;
    // Every type but the null one by name, in creation order. Interning looks up the name a
    // new type would have and compares the candidates' structure: scanning every type for each
    // pointer, array, span or function type made building a module quadratic in its types.
    // Types never change their name, kind or structure after they are added.
    std::unordered_map<std::string, std::vector<uint32_t>> by_name_;
    void push(Type type);
    TypeId matching(const std::string& name, const std::function<bool(const Type&)>& same) const;
};
// Memoized concrete layouts for one type table and target. It runs the single MIR
// layout algorithm, so the interpreter, the backend, DWARF and value renderers agree
// on every size, alignment and member offset. Not thread-safe; types must not change.
class LayoutTable {
  public:
    LayoutTable(const Types& types, const TargetInfo& target) : query_(types, target.layout) {}
    std::optional<Layout> layout(TypeId id) {
        return query_.layout(id);
    }
    const std::vector<uint64_t>& field_offsets(TypeId id);
    const std::vector<uint32_t>& field_order(TypeId id);
    const std::vector<uint32_t>& field_positions(TypeId id);
    std::optional<uint64_t> payload_offset(TypeId id) {
        return query_.payload_offset(id);
    }
    std::optional<cfg::EnumShape> enum_shape(TypeId id) {
        return query_.enum_shape(id);
    }
    // The offset of a pointer word no value of `id` leaves null (cfg::LayoutQuery::niche).
    std::optional<uint64_t> niche(TypeId id) {
        return query_.niche(id);
    }

  private:
    cfg::LayoutQuery<const Types, TypeId> query_;
};
using cfg::Convention;
using Parameter = cfg::Parameter<TypeId>;
using Local = cfg::Local<TypeId>;
using Global = cfg::Global<TypeId>;
using cfg::Binary;
using cfg::Block;
using cfg::DropMode;
using cfg::Instruction;
using cfg::Op;
using cfg::Place;
using cfg::Projection;
using cfg::ProjectionKind;
using cfg::Terminator;
using cfg::TermKind;
using cfg::Unary;
using Function = cfg::Function<TypeId>;
struct Relocation {
    enum class Kind : uint8_t { Function, Global, String };
    uint64_t offset = 0;
    Kind kind = Kind::Function;
    uint32_t target = 0; // FunctionId, GlobalId, or Module::static_strings index
    uint64_t addend = 0; // bytes into a Global or String target; 0 for a Function
    uint32_t bytes(const TargetDataLayout& layout) const {
        return (kind == Kind::Function ? layout.function_pointer : layout.data_pointer).bytes();
    }
    bool operator==(const Relocation&) const = default;
};
// A global's link-time contents, laid out by the shared LayoutTable: target-endian bytes
// (empty: all zero), relocations ascending and non-overlapping, and the byte ranges
// [begin, end) without a value (padding, Uninit), which are zero in native code and
// uninitialized in the interpreter.
struct StaticData {
    bool present = false;
    std::vector<uint8_t> bytes;
    std::vector<Relocation> relocations;
    std::vector<std::pair<uint64_t, uint64_t>> undefined;
};
struct Interface {
    TypeId type;
    // Slots/table IDs are one-based. Ancestors are proper parent or capability-weakened views.
    std::vector<FunctionId> methods{FunctionId{}};
    std::vector<InterfaceId> ancestors;
    std::vector<std::pair<std::string, TypeId>> bindings;
    cfg::CallMode call_mode = cfg::CallMode::None;
    // Explicit protocol opt-in. Scoped concrete witnesses are readonly views;
    // existing compiler-generated formatting environments are also permitted.
    bool scoped_views = false;
};
struct Witness {
    InterfaceId interface;
    TypeId concrete;
    std::vector<FunctionId> methods{FunctionId{}};
    // A scoped closure uses zero for owning-only CallOnce ancestors. No legal
    // view conversion or invocation can select such a slot.
    std::vector<WitnessId> ancestors;
    // The table's name in every object that uses it: a stable symbol of its concrete and
    // erased types, so it does not depend on the rest of the program (the WitnessId does).
    std::string symbol;
};
// A test of a test build (`yugoc --test`). Index i is the generated dispatcher's case i;
// the entry returns Void, or the status of a Result test (0, or 102 for `.err`).
struct TestCase {
    std::string name;
    FunctionId entry;
    SourceSpan span;
    bool reports_result = false;
    std::optional<std::string> traps, skip;
};
// Dispatch arguments omit group-memory parameters. A single host parameter is A itself;
// multiple parameters form a tuple. Write views cross as identical pointer/count pairs.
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
        BlockWrite, // tile.BlockWrite: host tile.MatrixWrite<T>, device {*mut T, Int, Int}.
        Matrix,
        TextureRead
    } kind = Kind::Value;
    TypeId host, device;
    static constexpr uint32_t none = UINT32_MAX;
    uint32_t argument = none;
    uint64_t count = 0;
    // A buffer the host passes as WriteSpan<T> (a BlockWrite's first field), which the
    // runtime rewrites to the GPU's view of it.
    bool view() const {
        return kind == Kind::GridWrite || kind == Kind::AtomicSpan ||
               kind == Kind::UnsafeGridWrite || kind == Kind::GridChunks ||
               kind == Kind::BlockWrite;
    }
    bool group() const {
        return kind == Kind::GroupWrite || kind == Kind::GroupAtomics ||
               kind == Kind::UnsafeGroupMemory || kind == Kind::GroupTile;
    }
};
struct Entry {
    std::string name;
    FunctionId function;
    SourceSpan span;
    TypeId arguments, reference;
    TypeId info;
    uint32_t group_threads = 0;
    std::vector<EntryParameter> parameters;
    cfg::EntryStage stage = cfg::EntryStage::Compute;
    TypeId stage_struct, output;
    uint32_t position = 0;
    std::vector<cfg::EntryVarying> varyings;
    bool discards = false;
};
// The most threads a group of `kernel` may have: the smallest count of its GroupWrite
// parameters, where every thread owns the element at its local index (0: no limit).
inline uint64_t group_capacity(const Entry& kernel) {
    uint64_t capacity = 0;
    for (const auto& parameter : kernel.parameters) {
        if (parameter.kind == EntryParameter::Kind::GroupWrite &&
            (!capacity || parameter.count < capacity)) {
            capacity = parameter.count;
        }
    }
    return capacity;
}
template <class Types>
auto kernel_span(const Types& types, const EntryParameter& parameter) -> decltype(parameter.host) {
    return parameter.kind == EntryParameter::Kind::BlockWrite ||
                   parameter.kind == EntryParameter::Kind::Matrix
               ? types.record(parameter.host).fields[0].type
               : parameter.host;
}
struct Module;
// Whether kernel `kernel` of `module` reaches an operation that needs whole subgroups
// (cfg::raw_full_subgroup): the runtime and the simulator then refuse partial groups.
bool requires_full_subgroups(const Module& module, size_t kernel);
std::string matrix_operation_problem(const Types& types, cfg::RawOp op, TypeId t, TypeId u);
std::string x86_operation_problem(const Types& types, cfg::RawOp op, TypeId t);
std::string arm64_operation_problem(const Types& types, cfg::RawOp op, TypeId t, TypeId u);
AsmRegisterClass asm_operand_class(const Types& types, TypeId type,
                                   Architecture architecture = Architecture::Arm64,
                                   CpuFeatures features = {});
std::string asm_block_text(const cfg::AsmBlock& block,
                           Architecture architecture = Architecture::Arm64);
struct Module {
    using TypeId = mir::TypeId;
    using TypeKind = mir::TypeKind;
    using Function = mir::Function;
    TargetInfo target;
    std::vector<DeviceTarget> devices;
    bool gpu_is_simulator = false;
    // One compilation specializes for one resolved profile. Its canonical name
    // determines all capabilities, independently of how it will be executed.
    const DeviceTarget* device_target() const {
        return devices.empty() ? nullptr : &devices.front();
    }
    const DeviceCapabilities& device_capabilities() const {
        auto target = device_target();
        return target ? target->capabilities : reference_device_capabilities();
    }
    std::string device_identity() const {
        auto target = device_target();
        return (target ? target->name : std::string("none")) +
               (gpu_is_simulator ? "/simulator" : "/native");
    }
    Types types;
    BlobPool blobs;
    const std::string& constant_text(const Instruction& in) const {
        return in.blob ? blobs.get(in.blob) : in.text;
    }
    std::vector<Function> functions{Function{}};
    std::vector<Interface> interfaces{Interface{}};
    std::vector<Witness> witnesses{Witness{}};
    // Global IDs are initialization order. Storage is never function-owned.
    std::vector<Global> globals{Global{}};
    // Globals with static data are never published by an initializer and need no readiness check.
    std::vector<StaticData> statics{StaticData{}};
    // The targets of String relocations (a NUL follows each in memory).
    std::vector<std::string> static_strings;
    std::vector<FunctionId> initializers;
    FunctionId initializer;
    FunctionId main;
    std::vector<TestCase> tests;
    // Compute entries precede graphics entries; kernel references use this prefix.
    std::vector<Entry> entries;
    TypeId coroutine_context;
    bool borrow_checked = true;
    bool overflow_checked = true;
    // A symbol renamed with a compilation-local suffix after a collision must not
    // be linked across compilations.
    bool stable_symbols = true;
    // Lowering emitted a device operation (cfg::raw_device_only): host code must not reach
    // it (device::check_host).
    bool device_operations = false;
};
void rebuild_initializer(Module& module);
TypeId place_type(const Module& module, const Function& function, const Place& place);
struct CPlaceAccess {
    uint32_t alignment = UINT32_MAX; // No imported restriction until an explicit field is crossed.
    cfg::CFieldLayout field;
};
// Requires a structurally valid place. Alignment follows offsets, then resets at indirection.
CPlaceAccess c_place_access(const Module& module, const Function& function, const Place& place);
// Static evaluation budgets reset per module so static contents cannot depend on which
// other modules are compiled with it.
struct StaticLimits {
    uint64_t steps_per_global = 1000000, steps_per_module = 16000000;
};
void initialize_statics(Module& module, std::span<const BlockId> segments, Diagnostics& diagnostics,
                        const std::vector<bool>& standard = {},
                        const std::atomic<bool>* cancel = nullptr, const StaticLimits& limits = {});
// Whether a value of the type holds a cell (interior mutability) anywhere inline: such static
// data stays writable even for a `let`.
bool holds_cell(const Types& types, TypeId type, unsigned depth = 0);
// Structure verification precedes static evaluation; Linkage checks its output. Full
// verification is required before interpretation or backend emission.
enum class VerifyScope : uint8_t { Full, Structure, Linkage };
bool verify(const Module& module, Diagnostics& diagnostics, VerifyScope scope = VerifyScope::Full);
bool layout_coroutines(Module& module, Diagnostics& diagnostics);
bool check_borrows(const Module& module, Diagnostics& diagnostics,
                   const std::atomic<bool>* cancel = nullptr, unsigned jobs = 1,
                   const std::vector<bool>* scope = nullptr);
bool check_borrows(const Module& module, Diagnostics& diagnostics, const std::atomic<bool>* cancel,
                   unsigned jobs, const std::vector<bool>* scope,
                   const cfg::borrow::Budgets& budgets);
struct CopyForwardingStats {
    size_t limit = 0;
    size_t candidates = 0, forwarded = 0;
    size_t referenced = 0;
    size_t used = 0;
    size_t escaped = 0;
    size_t no_drop = 0;
    size_t budget = 0;
};
CopyForwardingStats forward_copies(Module& module, size_t limit = size_t{1} << 26);
// Whether instruction `at` of `block` is a call-access Address that reaches its local only
// during its one call: the call returns no view and takes no writable view to keep it in.
// Such an address does not count as taking the local's address.
bool transient_address(const Module& module, const Function& function, const Block& block,
                       size_t at);
struct ResultForwardingStats {
    size_t limit = 0;
    size_t candidates = 0, forwarded = 0;
    size_t live = 0;
    size_t addressed = 0;
    size_t mentioned = 0;
    size_t budget = 0;
};
ResultForwardingStats forward_results(Module& module, size_t limit = size_t{1} << 26);
std::vector<bool> mentioned_locals(const Function& function);
void report_last_use_copies(const Module& module, const Sources& sources, Diagnostics& diagnostics,
                            const std::vector<bool>& files, size_t limit = size_t{1} << 26);
enum class RuntimeFeature : uint8_t {
#define YUGO_RUNTIME_FEATURE(id, ...) id,
#include "yugo/runtime_features.def"
#undef YUGO_RUNTIME_FEATURE
};
std::string_view runtime_feature_explanation(RuntimeFeature feature);
std::string_view runtime_feature_help(RuntimeFeature feature);
class RuntimeFeatures {
  public:
    explicit RuntimeFeatures(const Module& module);
    std::optional<RuntimeFeature> of(TypeId type);
    std::optional<RuntimeFeature> of(const Function& function, const Instruction& instruction);
    bool fp_simd(TypeId type);
    bool fp_simd(const Function& function, const Instruction& instruction);

  private:
    std::optional<RuntimeFeature> classify(TypeId type, unsigned depth);
    bool fp_simd_type(TypeId type, unsigned depth);
    const Module& module_;
    std::vector<uint8_t> types_;   // 0 unknown, 1 none, 2 + feature.
    std::vector<uint8_t> fp_simd_; // 0 unknown, 1 no, 2 yes.
};
struct EnvironmentReach {
    // `through`: reached through a function value (1) or an `any` value (2), for E0851/E0852.
    std::vector<uint8_t> reached, destructor, through;
    std::vector<uint32_t> parent;
    std::vector<SourceSpan> call;
};
EnvironmentReach environment_reach(const Module& module);
void check_environment(const Module& module, Diagnostics& diagnostics,
                       const std::vector<bool>& standard_files);
enum class TrapKind : uint8_t {
    Overflow,
    Division,
    Shift,
    Conversion,
    Bounds,
    Explicit,
    Argument,
    Runtime,
    Indirect,
    Foreign,
    State,
    Null
};
inline constexpr unsigned trap_kind_count = 12;
std::string_view trap_kind_name(TrapKind kind);
struct TrapSite {
    SourceSpan span;
    TrapKind kind;
    std::string subject;
};
class CallTargets {
  public:
    explicit CallTargets(const Module& module);
    // The functions an IndirectCall, DynamicCall or CallableConsume can reach; null when it
    // cannot be followed, or `in` is no such call.
    const std::vector<FunctionId>* of(const Function& function, const Instruction& in) const;
    // Whether the program holds a nil value of function type `type`: a call through such a
    // value checks for null.
    bool nullable(TypeId type) const;
    // The environment's memcpy, memmove, memset, memcmp and bcmp written in Yugo (exported
    // definitions): code generation may call them from any function, for copies, fills and
    // comparisons no source line calls.
    const std::vector<FunctionId>& memory_functions() const {
        return memory_;
    }

  private:
    void expose(TypeId type, std::vector<uint8_t>& seen, unsigned depth);
    void expose_interface(InterfaceId interface, unsigned depth);
    bool matches(TypeId type, const Function& target) const;
    const Module& module_;
    std::vector<uint8_t> exposed_, exposed_interfaces_, nullable_;
    std::vector<FunctionId> taken_;
    std::vector<FunctionId> memory_;
    mutable std::unordered_map<uint32_t, std::vector<FunctionId>> values_;
    std::map<std::pair<uint32_t, uint32_t>, std::vector<FunctionId>> methods_;
};
class TrapPredicate {
  public:
    TrapPredicate(const Module& module, const std::vector<bool>& standard_files,
                  const CallTargets& targets);
    std::vector<TrapSite> sites(uint32_t function);

  private:
    const Module& module_;
    const std::vector<bool>& standard_files_;
    const CallTargets& targets_;
    RuntimeFeatures features_;
};
struct DestructorRun {
    FunctionId destructor;
    SourceSpan span;
};
std::vector<DestructorRun> destructors_run(const Module& module, const Function& function);
struct Callee {
    FunctionId function;
    SourceSpan span;
    bool destructor = false;
    // A candidate of a call through a function value (1) or `any` (2), or an implicit call
    // of a memory function (3).
    uint8_t through = 0;
};
std::vector<Callee> callees(const Module& module, const Function& function,
                            const CallTargets* targets = nullptr);
std::vector<uint8_t> may_reach(const Module& module, std::vector<uint8_t> sites,
                               const CallTargets* targets = nullptr);
std::vector<uint8_t> may_trap(const Module& module, const std::vector<bool>& standard_files);
void check_no_trap(const Module& module, Diagnostics& diagnostics,
                   const std::vector<bool>& standard_files);
enum class AllocationKind : uint8_t { Heap, Runtime, Foreign, Indirect };
inline constexpr unsigned allocation_kind_count = 4;
std::string_view allocation_kind_name(AllocationKind kind);
struct AllocationSite {
    SourceSpan span;
    AllocationKind kind;
    std::string subject;
};
std::vector<AllocationSite> allocation_sites(const Module& module, const Function& function,
                                             const CallTargets& targets);
std::vector<uint8_t> may_allocate(const Module& module);
void check_no_alloc(const Module& module, Diagnostics& diagnostics,
                    const std::vector<bool>& standard_files);
std::vector<LocalId> consumed_operands(const Module& module, const Function& function,
                                       const Instruction& instruction);
struct DumpOptions {
    bool debug = false;
    const Sources* sources = nullptr;
};
std::string dump(const Module& module, const DumpOptions& options = {});
}
#endif
