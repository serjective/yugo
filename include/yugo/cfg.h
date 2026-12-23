#ifndef YUGO_CFG_H
#define YUGO_CFG_H
#include "yugo/blobs.h"
#include "yugo/cfg/asm.h"
#include "yugo/cfg/c_layout.h"
#include "yugo/support.h"
#include "yugo/target.h"
#include <algorithm>

// Shared control-flow vocabulary. Semantic analysis and MIR use distinct type
// IDs and type tables; an abstract CFG is never a concrete MIR module.
namespace yugo::cfg {
using FunctionId = Id<struct FunctionTag>;
using LocalId = Id<struct LocalTag>;
using GlobalId = Id<struct GlobalTag>;
using BlockId = Id<struct BlockTag>;
using InterfaceId = Id<struct InterfaceTag>;
using WitnessId = Id<struct WitnessTag>;
using MethodSlot = Id<struct MethodSlotTag>;
using ScopeId = Id<struct ScopeTag>;
// Out is exclusive like Inout, but its storage must initially hold no value.
enum class Convention { Owned, Borrowing, Inout, Out };
// Passed as an exclusive, writable address: inout and out parameters.
inline bool exclusive(Convention convention) {
    return convention == Convention::Inout || convention == Convention::Out;
}
enum class MatrixRole : uint8_t { None, Left, Right, Accumulator };
// Lexical regions for debuggers and diagnostics. Lowering records one per source
// block, match arm and loop binding region. Scope 1 is a function's outermost scope
// (parameters and captures); parents precede children, and a child's span lies within
// its parent's span. Zero means "no recorded scope" and denotes the function scope.
struct DebugScope {
    ScopeId parent;
    SourceSpan span;
};
// Why a local exists. Debuggers show Source, Parameter and Capture locals; temporaries
// and synthesized expansion state (such as iteration cursors) remain hidden.
enum class LocalOrigin : uint8_t { Temporary, Source, Parameter, Capture, Synthesized };
enum class CallMode { None, Read, Mutating, Consuming };
inline Convention call_convention(CallMode mode) {
    return mode == CallMode::Consuming  ? Convention::Owned
           : mode == CallMode::Mutating ? Convention::Inout
                                        : Convention::Borrowing;
}
// An input dependency selects structural storage without traversing a pointer,
// array, heap owner or opaque type. Empty paths preserve whole-input contracts.
struct BorrowSource {
    uint32_t input = 0;
    std::vector<uint32_t> path;
    BorrowSource(uint32_t input = 0, std::vector<uint32_t> path = {})
        : input(input), path(std::move(path)) {}
    auto operator<=>(const BorrowSource&) const = default;
    std::string suffix() const {
        std::string text;
        for (auto field : path) {
            text += "." + std::to_string(field);
        }
        return text;
    }
};
// The inputs of one scoped result component. The path uses member indices as the
// borrow engine enumerates scoped leaves: a record or tuple field, a coroutine frame
// input, or an enum variant followed by its payload tuple's fields. Components end at
// or above arrays, views, owners and type parameters.
struct BorrowComponent {
    std::vector<uint32_t> path;
    std::vector<BorrowSource> sources;
    auto operator<=>(const BorrowComponent&) const = default;
};
// Canonical, sorted, unique input selectors. With no components, every scoped
// result component depends conservatively on all sources. Otherwise each component
// (sorted, prefix-free, covering every scoped leaf, collapsed wherever siblings agree)
// depends on its own subset and `sources` is their union. `independent` is `from ()`:
// a scoped result that borrows no input. The contract is checked structurally even
// when its lifetime/exclusivity obligations are trusted.
struct BorrowContract {
    std::vector<BorrowSource> sources;
    std::vector<BorrowComponent> components = {};
    bool independent = false;
    // Sorted subset of sources whose results borrow only captured referents, never
    // the input's storage. Frozen at declaration; specialization may only remove it.
    std::vector<BorrowSource> referent_sources = {};
    // Opaque scoped protocol inputs retain storage AND captured dependencies even
    // after specialization to a descriptor. Disjoint from referent_sources.
    std::vector<BorrowSource> lending_sources = {};
    bool lends_storage(const BorrowSource& input) const {
        return std::binary_search(lending_sources.begin(), lending_sources.end(), input);
    }
    bool referents_only(const BorrowSource& input) const {
        return std::binary_search(referent_sources.begin(), referent_sources.end(), input);
    }
    bool empty() const {
        return sources.empty();
    }
    bool declared() const {
        return !sources.empty() || independent;
    }
    bool contains(const BorrowSource& input) const {
        return std::binary_search(sources.begin(), sources.end(), input);
    }
    template <class Leaf> const std::vector<BorrowSource>& inputs_for(const Leaf& leaf) const {
        for (const auto& component : components) {
            if (component.path.size() <= leaf.size() &&
                std::equal(component.path.begin(), component.path.end(), leaf.begin())) {
                return component.sources;
            }
        }
        return sources;
    }
    BorrowContract shifted(uint32_t by) const {
        auto result = *this;
        for (auto& source : result.sources) {
            source.input += by;
        }
        for (auto& source : result.referent_sources) {
            source.input += by;
        }
        for (auto& source : result.lending_sources) {
            source.input += by;
        }
        for (auto& component : result.components) {
            for (auto& source : component.sources) {
                source.input += by;
            }
        }
        return result;
    }
    BorrowContract with_input(uint32_t input) const {
        auto result = *this;
        auto add = [&](std::vector<BorrowSource>& sources) {
            if (!std::binary_search(sources.begin(), sources.end(), input)) {
                sources.insert(std::lower_bound(sources.begin(), sources.end(), input), input);
            }
        };
        add(result.sources);
        std::erase(result.referent_sources, input);
        std::erase(result.lending_sources, input);
        for (auto& component : result.components) {
            add(component.sources);
        }
        result.independent = false;
        return result;
    }
    // `input` removed from every component and the union; later inputs move down by
    // one when `shift`, as when a hidden environment input becomes a separate flag.
    BorrowContract without_input(uint32_t input, bool shift) const {
        auto result = *this;
        auto remove = [&](std::vector<BorrowSource>& sources) {
            std::erase_if(sources, [&](const auto& source) { return source.input == input; });
            if (shift) {
                for (auto& source : sources) {
                    source.input -= source.input > input ? 1 : 0;
                }
            }
        };
        remove(result.sources);
        remove(result.referent_sources);
        remove(result.lending_sources);
        for (auto& component : result.components) {
            remove(component.sources);
        }
        return result;
    }
    bool everywhere(uint32_t input) const {
        return std::all_of(components.begin(), components.end(), [&](const auto& component) {
            return std::binary_search(component.sources.begin(), component.sources.end(), input);
        });
    }
    template <class Name> std::string describe(Name name) const {
        auto list = [&](const std::vector<BorrowSource>& sources) {
            std::string text = sources.size() == 1 ? "" : "(";
            for (size_t i = 0; i < sources.size(); ++i) {
                text += (i ? ", " : "") + name(sources[i].input) + sources[i].suffix();
                if (referents_only(sources[i])) {
                    text += "[referents]";
                } else if (lends_storage(sources[i])) {
                    text += "[lending]";
                }
            }
            return text + (sources.size() == 1 ? "" : ")");
        };
        if (independent) {
            return "()";
        }
        if (components.empty()) {
            auto text = list(sources);
            return sources.size() == 1 ? "(" + text + ")" : text;
        }
        std::string text = "(";
        for (size_t c = 0; c < components.size(); ++c) {
            text += c ? ", " : "";
            for (auto index : components[c].path) {
                text += "." + std::to_string(index);
            }
            text += ": " + list(components[c].sources);
        }
        return text + ")";
    }
    bool operator==(const BorrowContract&) const = default;
    // A witness may promise fewer dependencies than its requirement, never more.
    bool satisfies(const BorrowContract& expected) const {
        return sources == expected.sources && components == expected.components &&
               independent == expected.independent &&
               std::includes(referent_sources.begin(), referent_sources.end(),
                             expected.referent_sources.begin(), expected.referent_sources.end()) &&
               std::includes(expected.lending_sources.begin(), expected.lending_sources.end(),
                             lending_sources.begin(), lending_sources.end());
    }
};
template <class TypeId> struct Parameter {
    std::string name, label;
    TypeId type;
    Convention convention = Convention::Owned;
};
template <class TypeId> struct Local {
    std::string name;
    TypeId type;
    SourceSpan span;
    bool mutable_local = false;
    bool parameter = false;
    Convention convention = Convention::Owned;
    bool single_initialization = false;
    ScopeId scope = {};
    LocalOrigin origin = LocalOrigin::Temporary;
};
enum class ProjectionKind {
    Field,
    Index,
    Dereference,
    Payload,
    OwnerPayload,
    GuardPayload,
    SpanIndex
};
struct Projection {
    ProjectionKind kind = ProjectionKind::Field;
    uint32_t field = 0;
    LocalId index;
    // The producer guarantees 0 <= index < count, allowing native guards to be omitted.
    // The interpreter still checks; formal verification proves bounds independently.
    bool in_range = false;
};
// Roots share an index representation, never an ownership or lifetime domain.
// A null root is the canonical local zero; global zero is invalid.
struct PlaceRoot {
    enum class Kind { Local, Global } kind = Kind::Local;
    uint32_t value = 0;
    PlaceRoot() = default;
    PlaceRoot(LocalId id) : value(id.value) {}
    PlaceRoot(GlobalId id) : kind(Kind::Global), value(id.value) {}
    explicit PlaceRoot(uint32_t index) : value(index) {}
    bool is_local() const {
        return kind == Kind::Local;
    }
    bool is_global() const {
        return kind == Kind::Global;
    }
    LocalId local() const {
        return is_local() ? LocalId{value} : LocalId{};
    }
    GlobalId global() const {
        return is_global() ? GlobalId{value} : GlobalId{};
    }
    explicit operator bool() const {
        return value != 0;
    }
    bool operator==(const PlaceRoot&) const = default;
};
struct Place {
    PlaceRoot base;
    std::vector<Projection> projections;
};
// Alignment zero means natural alignment; retained implies used.
struct Placement {
    std::string section;
    uint32_t alignment = 0;
    bool weak = false, used = false, retained = false;
    bool operator==(const Placement&) const = default;
};
inline bool valid_section_name(std::string_view name) {
    if (name.empty() || name.size() > 255) {
        return false;
    }
    for (char c : name) {
        if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
              c == '_' || c == '.' || c == '$' || c == '-')) {
            return false;
        }
    }
    return true;
}
inline bool valid_placement(const Placement& placement) {
    auto alignment = placement.alignment;
    return (alignment & (alignment - 1)) == 0 && alignment <= 65536 &&
           (placement.section.empty() || valid_section_name(placement.section)) &&
           (!placement.retained || placement.used);
}
enum class InlinePolicy : uint8_t { Default, Always, Never, Available };
template <class TypeId> struct Global {
    std::string name;
    TypeId type;
    SourceSpan span;
    bool mutable_global = false;
    bool external = false, volatile_access = false;
    std::string symbol = {};
    bool static_storage = false, zeroed = false, exported = false;
    Placement placement = {};
    // The declaring source module (Compilation::source_modules), whose initializer
    // publishes this global; zero in hand-built MIR, which has one initializer.
    uint32_t owner = 0;
};
enum class Unary { Negate, Not, Complement };
enum class Binary {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    BitAnd,
    BitOr,
    BitXor,
    ShiftLeft,
    ShiftRight
};
// Native GPU statements use value operands only. Names are in input order, followed
// by the one output. Their concrete scalar types come from the instruction locals.
using GpuNativeId = Id<struct GpuNativeTag>;
enum class GpuDialect : uint8_t { Msl, Ptx };
enum class GpuParticipation : uint8_t { Lane, Subgroup };
struct GpuNative {
    GpuDialect dialect = GpuDialect::Msl;
    GpuParticipation participation = GpuParticipation::Lane;
    SourceSpan template_span;
    std::string text;
    std::vector<std::string> names;
};
enum class RawOp {
    None,
#define YUGO_RAW(op, ...) op,
#include "yugo/raw.def"
#undef YUGO_RAW
};
enum class DeviceBuiltin : uint8_t {
    None,
#define YUGO_DEVICE_BUILTIN(builtin, ...) builtin,
#include "yugo/device_builtins.def"
#undef YUGO_DEVICE_BUILTIN
};
// Interpreted in the owning CFG type universe, remapped by body lowering.
using TypeOperand = Id<struct TypeOperandTag>;
enum class Op {
    CompileTimeQuery, // Compiler-only evaluation IR; executable MIR rejects it.
    Raw,
    Constant,
    Load,
    Move,
    Store,
    // Consumes one owned operand into the next global in initialization order.
    // Only the module initializer may publish; ordinary access requires readiness.
    GlobalInit,
    Drop,
    Unary,
    Binary,
    // Only nontrapping lane operations use this form; integer arithmetic wraps and checked
    // must be false.
    LaneUnary,
    LaneBinary,
    Cast,
    Call,
    FunctionAddress,
    IndirectCall,
    DynamicBorrow,
    DynamicErase,
    DynamicUpcast,
    DynamicCall,
    CallableConsume,
    OwnerExtract,
    SystemAllocator,
    AllocatorCreate,
    OwnerAllocate,
    OwnerDowngrade,
    OwnerUpgrade,
    OwnerShare,
    OwnerTakeUnique,
    SpanFromArray,
    SpanSplit,
    SpanReadOnly,
    SpanReborrow, // Nonconsuming view of a span place; borrows its underlying elements.
    SpanCount,
    StorageAllocate,
    StorageCount,
    StorageCapacity,
    StorageAllocator,
    StorageAppend,
    StoragePop,
    StoragePopFront,
    StorageMove,
    StorageTruncate,    // (inout Storage<T>, Int) -> Bool; destroys the tail last to first.
    StorageAppendBytes, // (inout Storage<u8>, ReadSpan<u8>) -> Bool; all or nothing.
    // (inout Storage<Uninit<T>>, Int) -> Bool: raises the count by n without writing a byte
    // when 0 <= n <= capacity - count (compacting like append); otherwise nothing changes.
    StorageExtendUninit,
    StorageSpan,
    ArenaCreate,
    ArenaAllocator,
    ArenaReset,
    GuardAcquire,
    // (worker, owned input[, Int stack bytes]) -> Result<handle, input>.
    // The optional size is for owned workers. Zero uses the platform default.
    ThreadSpawn,
    ThreadJoin,
    // Submits GPU work: (worker, value, queue) -> GpuPending. Begins a batch on the queue,
    // calls the safe worker(value, batch handle), which consumes the value and encodes
    // dispatches, then commits the batch. The guard pins the value's loans until it is
    // waited on or dropped.
    GpuSubmit,
    GpuHandle,
    Trap,
    Construct,
    // Copies one live Copyable operand into every element of a fixed-array result.
    // The count comes from the result type (symbolic in semantic CFGs). The seed
    // is not consumed, including for zero elements, and keeps its normal cleanup.
    ArrayRepeat,
    Variant,
    Tag,
    // Reads the tag of the enum stored at `place` without copying or moving it: a
    // read-only access producing U32. Pattern tests use it for nested payloads and
    // borrowed subjects, so matching never consumes before an arm is chosen.
    PlaceTag,
    ExtractPayload,
    // Consumes a complete tuple or destructor-free non-union record, transferring
    // every field in storage order into distinct outputs (replacing old values).
    // Partial output lists and bypassing a destructor are always invalid.
    Unpack,
    Address,
    KernelReference,
    Print,
    Assert,
    // Resumes the frame at a writable place with operand 0 (the current Context
    // reference), producing Poll<Output>. The frame must not move after its first
    // poll; polling a running or completed frame traps.
    CoroutinePoll,
    // Only in coroutine bodies: the Context reference of the current resume. It is
    // valid until the next suspension.
    CoroutineContext,
    // Only in bodies whose kind takes a resume input (coroutine_policy): consumes that input,
    // the owned operand of the CoroutinePoll that resumed it.
    CoroutineInput,
    // Only in bodies whose kind requests (coroutine_policy), as the last instruction before a
    // Suspend: consumes operand 0 as the request this resume produces (step case 2).
    CoroutineRequest,
    // Only in generator bodies, as the last instruction before every Suspend except
    // the entry one: consumes operand 0 as the element that this resume produces.
    CoroutineYield,
    // Operands follow input order; the result holds outputs in block order. Without explicit
    // memory options, assembly may access any raw-pointer-reachable memory.
    Asm,
    // Every covered slot must be dead. The address has exactly one Out call use later in
    // the same block.
    OutAddress,
    // `place` now holds what the call returning operand 0 put there: valid only where
    // operand 0 (a Result) is known to be `.ok`, on every path from the call through a
    // branch on its tag. Without an operand it directly follows an infallible call. It
    // defines the place: the local's live flag, or the Out slot's flag, is set; a raw
    // pointee has none.
    OutCommit,
    // (Int count, borrowing Allocator) -> Optional<Storage<T>>. On success all
    // count elements are live all-zero values; requires ZeroValid T. Appended to
    // preserve the numeric encodings of existing instructions.
    StorageAllocateZeroed,
    // integer is a zero-based GpuNativeId. No memory or ownership effects.
    GpuNative
};
enum class DropMode { IfLive, RequireLive };
// Permission restricted to one direct call. Only Address may carry this link;
// mandatory validation forbids copying, escaping or reusing its result.
struct CallAccess {
    FunctionId callee;
    uint32_t input = 0;
    auto operator<=>(const CallAccess&) const = default;
};
struct Instruction {
    Op op = Op::Constant;
    RawOp raw = RawOp::None;
    TypeOperand element_type, target_type;
    SourceSpan span;
    LocalId result;
    std::vector<LocalId> operands;
    std::vector<LocalId> outputs;
    Place place;
    FunctionId callee;
    WitnessId witness;
    Unary unary = Unary::Negate;
    Binary binary = Binary::Add;
    uint64_t integer = 0;
    double floating = 0;
    std::string text;
    // Constant byte/text payload in the owning module pool; exclusive with text.
    BlobId blob;
    bool checked = true;
    // Integer + - * and negation written with an ordinary operator: checked when the build
    // checks overflow, so a possible trap in some profile (@no_trap). Wrapping operators and
    // the compiler's own arithmetic leave it false.
    bool overflow = false;
    DropMode drop_mode = DropMode::IfLive;
    // A Store into an Out slot proven empty on every path has no old value to destroy;
    // the backend may construct the new value directly in that slot.
    bool initializing = false;
    // Cleanup must already have run and operands must outlive the caller frame. The block
    // immediately returns the tail call result, or is unreachable for Never.
    bool tail = false;
    uint32_t variant = 0;
    ScopeId scope = {};
    uint32_t statement = 0;
    CallAccess call_access = {};
};
// Coroutine bodies only. Suspend yields Poll.pending; `first` is the resume target
// and `second` the cancellation target, reached when a suspended frame is dropped.
// Cancel ends a cancellation path after its cleanup, like Return without a value.
enum class TermKind { None, Jump, Branch, Return, Unreachable, Suspend, Cancel };
struct Terminator {
    TermKind kind = TermKind::None;
    SourceSpan span;
    LocalId value;
    BlockId first, second;
    ScopeId scope = {};
    uint32_t statement = 0;
};
struct Block {
    std::vector<Instruction> instructions;
    Terminator terminator;
};
template <class TypeId> struct FunctionType {
    std::vector<TypeId> parameters;
    TypeId result;
    bool unsafe = false;
    // Empty conventions is the canonical all-owned signature, preserving the
    // compact representation and source compatibility of existing clients.
    std::vector<Convention> conventions = {};
    BorrowContract borrow_contract = {};
    bool borrows_environment = false;
    // Collect-only evidence counts trailing handler parameters; MIR treats them as ordinary
    // parameters.
    uint32_t evidence = 0;
    // Collect-only rows expand into trailing handler parameters during substitution.
    TypeId row = {};
    bool variadic = false;
    bool stdcall = false;
    Convention convention(size_t index) const {
        return conventions.empty() ? Convention::Owned : conventions.at(index);
    }
    void canonicalize() {
        if (std::all_of(conventions.begin(), conventions.end(),
                        [](Convention mode) { return mode == Convention::Owned; })) {
            conventions.clear();
        }
    }
    // Parameter names are not type identity. Canonical p0/p1 names make the
    // dependency indices readable without retaining source syntax in MIR.
    template <class Name> std::string display(Name type_name) const {
        std::string result_name = unsafe ? "unsafe " : "";
        result_name += stdcall ? "stdcall (" : "(";
        auto declared = parameters.size() - std::min<size_t>(evidence, parameters.size());
        for (size_t i = 0; i < declared; ++i) {
            result_name += i ? ", " : "";
            if (borrow_contract.declared()) {
                result_name += "p" + std::to_string(i) + ": ";
            }
            auto mode = convention(i);
            result_name += mode == Convention::Borrowing ? "borrowing "
                           : mode == Convention::Inout   ? "inout "
                           : mode == Convention::Out     ? "out "
                                                         : "";
            result_name += type_name(parameters[i]);
            if (result_name.size() > 4096) {
                throw std::length_error("function type description exceeds 4096 bytes");
            }
        }
        if (variadic) {
            result_name += parameters.empty() ? "..." : ", ...";
        }
        result_name += ") -> " + type_name(result);
        if (borrows_environment && borrow_contract.components.empty()) {
            result_name += " from (self";
            for (auto source : borrow_contract.sources) {
                result_name += ", p" + std::to_string(source.input) + source.suffix();
                if (borrow_contract.referents_only(source)) {
                    result_name += "[referents]";
                } else if (borrow_contract.lends_storage(source)) {
                    result_name += "[lending]";
                }
            }
            result_name += ")";
        } else if (borrow_contract.declared() || borrows_environment) {
            // The environment, when borrowed, is an input of every component.
            result_name += borrows_environment ? " from self " : " from ";
            result_name += borrow_contract.describe(
                [](uint32_t source) { return "p" + std::to_string(source); });
        }
        for (size_t i = declared; i < parameters.size(); ++i) {
            auto effect = type_name(parameters[i]);
            if (effect.starts_with("any ")) {
                effect = effect.substr(4);
            }
            result_name += (i == declared ? " uses " : ", ") + effect;
        }
        if (row != TypeId{}) {
            result_name += (declared == parameters.size() ? " uses " : ", ") + type_name(row);
        }
        if (result_name.size() > 4096) {
            throw std::length_error("function type description exceeds 4096 bytes");
        }
        return result_name;
    }
    bool operator==(const FunctionType&) const = default;
};
template <class TypeId> BorrowContract receiver_contract(const FunctionType<TypeId>& callable) {
    auto contract = callable.borrow_contract.shifted(1);
    return callable.borrows_environment ? contract.with_input(0) : contract;
}
// Shared and Weak count without atomics and stay on one thread. AtomicShared and AtomicWeak
// (`sync.Shared`, `sync.Weak` in source) count atomically and may cross threads. New kinds
// are appended: ordinals are part of type identities.
enum class OwnerKind {
    Shared,
    Unique,
    Weak,
    Allocator,
    Storage,
    Arena,
    Kutu,
    Mutex,
    Thread,
    AtomicShared,
    AtomicWeak
};
inline constexpr OwnerKind last_owner_kind = OwnerKind::AtomicWeak;
// Strong reference-counted handles of either family.
inline bool shared_family(OwnerKind kind) {
    return kind == OwnerKind::Shared || kind == OwnerKind::AtomicShared;
}
// Weak handles of either family.
inline bool weak_family(OwnerKind kind) {
    return kind == OwnerKind::Weak || kind == OwnerKind::AtomicWeak;
}
inline bool atomic_owner(OwnerKind kind) {
    return kind == OwnerKind::AtomicShared || kind == OwnerKind::AtomicWeak;
}
// The weak kind a strong handle downgrades to, and the strong kind a weak one upgrades to.
inline OwnerKind weak_of(OwnerKind shared) {
    return shared == OwnerKind::AtomicShared ? OwnerKind::AtomicWeak : OwnerKind::Weak;
}
inline OwnerKind shared_of(OwnerKind weak) {
    return weak == OwnerKind::AtomicWeak ? OwnerKind::AtomicShared : OwnerKind::Shared;
}
inline bool owner_has_payload(OwnerKind kind) {
    return kind != OwnerKind::Allocator && kind != OwnerKind::Arena;
}
inline std::string_view owner_name(OwnerKind kind) {
    switch (kind) {
    case OwnerKind::Shared:
        return "Shared";
    case OwnerKind::Unique:
        return "Unique";
    case OwnerKind::Weak:
        return "Weak";
    case OwnerKind::Allocator:
        return "Allocator";
    case OwnerKind::Storage:
        return "Storage";
    case OwnerKind::Arena:
        return "Arena";
    case OwnerKind::Kutu:
        return "Kutu";
    case OwnerKind::Mutex:
        return "Mutex";
    case OwnerKind::Thread:
        return "Thread";
    case OwnerKind::AtomicShared:
        return "sync.Shared";
    case OwnerKind::AtomicWeak:
        return "sync.Weak";
    }
    return "<invalid owner>";
}
inline bool owner_copyable(OwnerKind kind) {
    return shared_family(kind) || weak_family(kind) || kind == OwnerKind::Allocator ||
           kind == OwnerKind::Arena;
}
// A scoped thread handle is a guard over its running worker: it pins the loans
// captured by the worker's input until join or drop, and dropping it joins. A pending GPU
// submission likewise pins the loans its encoder captured until it is waited on or dropped,
// and dropping it waits; it has no payload (its element is `()`).
enum class GuardKind { KutuRead, KutuWrite, Mutex, ScopedThread, GpuPending };
inline bool pinning_guard(GuardKind kind) {
    return kind == GuardKind::ScopedThread || kind == GuardKind::GpuPending;
}
inline std::string_view guard_name(GuardKind kind) {
    switch (kind) {
    case GuardKind::KutuRead:
        return "KutuReadGuard";
    case GuardKind::KutuWrite:
        return "KutuWriteGuard";
    case GuardKind::Mutex:
        return "MutexGuard";
    case GuardKind::ScopedThread:
        return "ScopedThread";
    case GuardKind::GpuPending:
        return "GpuPending";
    }
    return "<invalid guard>";
}
inline OwnerKind guard_owner(GuardKind kind) {
    return kind == GuardKind::Mutex ? OwnerKind::Mutex
           : pinning_guard(kind)    ? OwnerKind::Thread
                                    : OwnerKind::Kutu;
}
// Explicit-lifetime storage has exactly the payload layout, but no implicit drop.
// Uninit and Manual are distinct opaque types, both move-only.
template <class TypeId> struct ManualStorageType {
    TypeId element;
    bool initialized = false;
};
// Inline interior-mutability storage with exactly the element layout. Atomic
// cells hold scalar/pointer values changed only by atomic operations; unsafe cells
// expose a raw pointer through a shared borrow. Both are noncopyable and have no
// field projections. Atomic cells never need drop; unsafe cells drop their value.
template <class TypeId> struct CellType {
    TypeId element;
    bool atomic = false;
};
template <class TypeId> struct GuardType {
    GuardKind kind = GuardKind::KutuRead;
    TypeId element;
};
template <class TypeId> struct SpanType {
    TypeId element;
    bool writable = false;
};
template <class TypeId> struct OwnerType {
    OwnerKind kind = OwnerKind::Shared;
    TypeId element;
};
// Entry block 1 suspends without running the body so cancellation can destroy an unpolled
// frame's parameters. Step tags are ordered done, pending, yielded, requested, omitting
// unsupported cases. Awaiting kinds take Context; requesting kinds take the last answer.
enum class CoroutineKind : uint8_t {
    Awaits = 1,
    Yields = 2,
    Returns = 4,
    Requests = 8,
    Future = Awaits | Returns,
    Generator = Yields,
    Yielding = Yields | Returns,
    Requesting = Requests | Returns,
    AsyncRequesting = Awaits | Requests | Returns,
    GeneratorRequesting = Yields | Requests,
    AsyncGenerator = Awaits | Yields,
    AsyncGeneratorRequesting = Awaits | Yields | Requests,
    YieldingRequesting = Yields | Returns | Requests,
};
constexpr bool coroutine_has(CoroutineKind kind, CoroutineKind part) {
    return (static_cast<uint8_t>(kind) & static_cast<uint8_t>(part)) != 0;
}
constexpr bool valid_coroutine_kind(CoroutineKind kind) {
    auto bits = static_cast<uint8_t>(kind);
    return (bits & ~15u) == 0 && (bits & 11u) != 0;
}
enum class StepCase : uint8_t { Done, Pending, Yielded, Requested };
constexpr uint32_t step_tag(CoroutineKind kind, StepCase step) {
    uint32_t tag = 0;
    if (step == StepCase::Done) {
        return tag;
    }
    ++tag;
    if (step == StepCase::Pending) {
        return tag;
    }
    tag += coroutine_has(kind, CoroutineKind::Awaits);
    if (step == StepCase::Yielded) {
        return tag;
    }
    return tag + coroutine_has(kind, CoroutineKind::Yields);
}
constexpr uint32_t step_cases(CoroutineKind kind) {
    return step_tag(kind, StepCase::Requested) + coroutine_has(kind, CoroutineKind::Requests);
}
struct CoroutinePolicy {
    bool context;
    // The step takes an owned resume input (CoroutineInfo::context is its type, an
    // Optional<Answer> that is none at the first resume), and CoroutineInput consumes it.
    bool input;
    bool yields;
    // Case 0 carries the body's result (Poll.ready, Step.done); otherwise it is empty.
    bool returns_value;
    // Resuming a completed frame produces case 0 again instead of trapping.
    bool fused;
    // The frame may move between resumes, so a view of its own local cannot outlive a
    // suspension (E0231); a polled future stays in place.
    bool movable;
    // CoroutineRequest fills the requested case's payload, which the driver answers. With
    // `context` and `input` both, the context pointer addresses a record {Ref<core.Context>,
    // input}.
    bool requests;
    const char* noun;
};
constexpr const char* coroutine_noun(CoroutineKind kind) {
    switch (kind) {
    case CoroutineKind::Future:
        return "future";
    case CoroutineKind::Generator:
        return "generator";
    case CoroutineKind::Yielding:
        return "Yield<T> function";
    case CoroutineKind::Requesting:
        return "suspending function";
    case CoroutineKind::AsyncRequesting:
        return "async suspending function";
    case CoroutineKind::GeneratorRequesting:
        return "suspending generator";
    case CoroutineKind::AsyncGenerator:
        return "async generator";
    case CoroutineKind::AsyncGeneratorRequesting:
        return "async suspending generator";
    case CoroutineKind::YieldingRequesting:
        return "suspending Yield<T> function";
    default:
        return "coroutine";
    }
}
constexpr const char* coroutine_article(CoroutineKind kind) {
    auto first = coroutine_noun(kind)[0];
    return first == 'a' || first == 'e' || first == 'i' || first == 'o' || first == 'u' ? "an "
                                                                                        : "a ";
}
constexpr CoroutinePolicy coroutine_policy(CoroutineKind kind) {
    bool awaits = coroutine_has(kind, CoroutineKind::Awaits);
    bool yields = coroutine_has(kind, CoroutineKind::Yields);
    bool returns = coroutine_has(kind, CoroutineKind::Returns);
    bool requests = coroutine_has(kind, CoroutineKind::Requests);
    return {awaits,
            requests,
            yields,
            returns,
            yields && !returns,
            !awaits,
            requests,
            coroutine_noun(kind)};
}
template <class TypeId> struct CoroutineInfo {
    TypeId frame;
    TypeId poll;
    TypeId context;
    // Concrete layouts only: locals stored in the frame (the rest are per-resume).
    std::vector<LocalId> resident;
    CoroutineKind kind = CoroutineKind::Future;
};
// Instances are emitted in every reaching unit and coalesced by the linker. Declarations
// belong to their source unit; program definitions belong to unit zero.
enum class UnitKind : uint8_t { Program, Declaration, Instance };
template <class TypeId> struct Function {
    std::string name, symbol;
    // `owner` indexes Compilation::source_modules for a Declaration, and names the declaring
    // module of an Instance's generic declaration (zero when it has none); zero for Program.
    UnitKind unit_kind = UnitKind::Program;
    uint32_t owner = 0;
    std::vector<Parameter<TypeId>> parameters;
    TypeId result{1}; // Void has ID 1 in both type universes.
    SourceSpan span;
    bool external = false, exported = false, unsafe = false;
    bool variadic = false;
    bool stdcall = false;
    // Unresolved compile-time regions/metadata cannot establish body summaries.
    bool partition_summary = true;
    // Iterator values and next results promise disjoint mutable components. The borrow
    // pass validates this on return and instantiates it for opaque associated types.
    // This proof contract has no runtime representation or layout effect.
    bool disjoint_result = false;
    // Signature-only dynamic entries are never callable as ordinary functions.
    InterfaceId dynamic_interface;
    MethodSlot dynamic_slot;
    std::string dynamic_name;
    BorrowContract borrow_contract;
    std::vector<Local<TypeId>> locals{Local<TypeId>{}};
    // Empty for foreign declarations. Defined functions reserve block 0 and enter 1.
    std::vector<Block> blocks;
    std::optional<CoroutineInfo<TypeId>> coroutine;
    // Debug metadata. Scope zero is reserved. Artificial functions are compiler
    // adapters with no source body; debuggers step through them.
    std::vector<DebugScope> scopes{DebugScope{}};
    bool artificial = false;
    bool traced = false;
    // `@kernel`, `@vertex` or `@fragment`: a GPU entry point, listed in Module::entries;
    // never called directly.
    bool gpu_entry = false;
    // A selected @gpu_target helper has no host implementation of its own.
    bool gpu_target = false;
    DeviceBuiltin device_builtin = DeviceBuiltin::None;
    CpuFeatures cpu_features;
    std::vector<AsmBlock> asm_blocks;
    std::vector<GpuNative> gpu_native_blocks;
    bool naked = false;
    Placement placement;
    InlinePolicy inline_policy = InlinePolicy::Default;
    bool cold = false;
    // On external declarations, these flags are promises from the program.
    bool no_trap = false;
    bool no_alloc = false;
    bool allocates = false;
};
inline constexpr size_t inlinable_size = 32;
// Inline eligibility must depend on the function alone, never its callers, so cached
// module objects stay independent of the root program.
template <class TypeId> bool inlinable_across_units(const Function<TypeId>& function) {
    if (function.unit_kind != UnitKind::Declaration || function.external || function.exported ||
        function.naked || function.gpu_entry || function.traced || function.coroutine ||
        function.blocks.empty() || !function.asm_blocks.empty() ||
        !function.gpu_native_blocks.empty() || function.placement != Placement{} ||
        function.inline_policy == InlinePolicy::Never ||
        function.inline_policy == InlinePolicy::Always) {
        return false;
    }
    if (function.inline_policy == InlinePolicy::Available) {
        return true;
    }
    size_t size = 0;
    for (const auto& block : function.blocks) {
        size += block.instructions.size() + 1;
        if (size > inlinable_size) {
            return false;
        }
    }
    return true;
}
template <class TypeId>
const GpuNative* gpu_native(const Function<TypeId>& function, const Instruction& in) {
    if (in.op != Op::GpuNative || in.integer >= function.gpu_native_blocks.size()) {
        return nullptr;
    }
    auto id = GpuNativeId{static_cast<uint32_t>(in.integer)};
    return &function.gpu_native_blocks[id.value];
}
template <class TypeId> AsmId asm_id(const Function<TypeId>&, const Instruction& in) {
    return AsmId{static_cast<uint32_t>(in.integer)};
}
} // namespace yugo::cfg
#endif
