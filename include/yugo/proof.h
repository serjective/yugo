#ifndef YUGO_PROOF_H
#define YUGO_PROOF_H
#include "yugo/semantic.h"
#include <map>
#include <optional>

namespace yugo {
struct Compilation;
namespace proof {
enum class Backend { Lean, Hol4 };
inline std::string_view backend_name(Backend backend) {
    switch (backend) {
    case Backend::Lean:
        return "lean";
    case Backend::Hol4:
        return "hol4";
    }
    return "unknown";
}
inline std::optional<Backend> parse_backend(std::string_view name) {
    for (auto backend : {Backend::Lean, Backend::Hol4}) {
        if (backend_name(backend) == name) {
            return backend;
        }
    }
    return std::nullopt;
}
struct ExternalProof {
    Backend backend = Backend::Lean;
    std::string path;
    SourceSpan span;
};
struct ModelProgram;
using TypeId = Id<struct TypeTag>;
using ExprId = Id<struct ExprTag>;
using StmtId = Id<struct StmtTag>;
using VariableId = Id<struct VariableTag>;
using FunctionId = Id<struct FunctionTag>;
enum class TypeKind { Error, Void, Bool, MathInt, Native, Sequence, Record, Enum };
struct Type {
    TypeKind kind = TypeKind::Error;
    sem::TypeId native;
    TypeId element;
    uint32_t aggregate = 0;
    bool operator==(const Type&) const = default;
};
struct LogicalField {
    std::string name;
    TypeId type;
    bool operator==(const LogicalField&) const = default;
};
struct LogicalRecord {
    std::string name;
    std::vector<LogicalField> fields;
};
struct LogicalVariant {
    std::string name;
    TypeId payload;
    bool operator==(const LogicalVariant&) const = default;
};
struct LogicalEnum {
    std::string name;
    std::vector<LogicalVariant> variants;
};
enum class ExprKind {
    Integer,
    Boolean,
    Variable,
    Local,
    Size,
    Result,
    Unary,
    Binary,
    // A conversion of arguments[0]: checked (index 0, an obligation that the value fits) or
    // `truncating:` (index 1, the low bits, modulo 2^n), as in executable code.
    Cast,
    Old,
    Snapshot,
    Field,
    Index,
    Count,
    Call,
    Forall,
    Exists,
    Construct,
    Variant,
    IsVariant,
    Payload,
    Pointee,
    Capacity,
    Sequence,
    Callable,
    Bytes,
    // `if arguments[0] { arguments[1] } else { arguments[2] }` as a value; each branch is
    // defined only where its condition holds.
    Conditional,
    // Remaining bytes of a FixedRegion, before alignment padding.
    RegionRemaining,
    RawMemory
};
enum class RawPredicate : uint32_t {
    Readable,
    Writable,
    Initialized,
    Bytes,
    Derived,
    Disjoint,
    Aligned,
    Live
};
enum class SequenceOperation : uint32_t {
    Appending,
    Updating,
    DroppingLast,
    DroppingFirst,
    Subrange
};
struct Expression {
    ExprKind kind = ExprKind::Integer;
    TypeId type;
    SourceSpan span;
    TokenKind op = TokenKind::End;
    std::string literal;
    uint32_t index = 0;
    FunctionId function;
    VariableId variable;
    std::vector<ExprId> arguments;
    std::vector<sem::TypeId> type_arguments;
};
enum class StmtKind { Block, Let, Assign, Assert, Call, If, While, Return, Reveal };
struct Statement {
    StmtKind kind = StmtKind::Block;
    SourceSpan span;
    VariableId variable;
    ExprId expression;
    std::vector<StmtId> children;
    std::vector<ExprId> invariants, decreases;
    FunctionId function;
    uint32_t fuel = 0;
};
struct Variable {
    std::string name;
    TypeId type;
    SourceSpan span;
    bool mutable_variable = false;
};
enum class Mode { Executable, Specification, Proof };
struct Function {
    std::string name;
    SourceSpan span;
    NodeId declaration;
    sem::FunctionId executable;
    Mode mode = Mode::Executable;
    bool partial = false;
    TypeId result;
    std::vector<sem::ParameterId> generics;
    std::vector<VariableId> parameters;
    std::vector<std::string> labels;
    std::vector<ExprId> preconditions, postconditions, modifies, decreases;
    // Model-bound implementations must establish their handwritten requirements from
    // the model's domain, rather than silently intersecting the two input domains.
    std::vector<ExprId> admissibility;
    StmtId body;
    std::vector<FunctionId> dependencies;
    std::string lean_proof;
    SourceSpan lean_span;
    // Source-local alternatives. @lean remains represented by the legacy fields above.
    std::vector<ExternalProof> external_proofs;
    bool has_external_proof() const {
        return !lean_proof.empty() || !external_proofs.empty();
    }
    std::string_view proof_path(Backend backend) const {
        if (backend == Backend::Lean && !lean_proof.empty()) {
            return lean_proof;
        }
        for (const auto& proof : external_proofs) {
            if (proof.backend == backend) {
                return proof.path;
            }
        }
        return {};
    }
    uint32_t fuel = 1;
    bool opaque = false;
    bool requirement = false;
    FunctionId inherits;
    sem::ParameterId self_parameter;
    sem::TypeId self_type;
    // Requirement and witness parameters correspond by position. Default bodies share
    // the requirement parameters and need no mapping.
    std::vector<std::pair<sem::ParameterId, sem::ParameterId>> inherited_generics;
    // Contracts reading mutable captures cannot serve CallMut bounds: calls change that state.
    bool mutable_contract = false;
    sem::TypeId invariant_of;
};
struct Loop {
    SourceSpan span;
    std::vector<ExprId> invariants, decreases;
    cfg::BlockId header, body, exit;
    // For-range induction uses the hidden progress/upper values, not a sampled size.
    cfg::LocalId progress, upper, lower, binding;
    bool inclusive = false;
};
// The clauses at a label of an asm block. A general register named in them is an integer
// variable: the register's signed value at the label, or, when the register holds an address
// into a span there, its byte offset from the span's first element.
struct AsmLoop {
    SourceSpan span;
    std::vector<ExprId> invariants, decreases;
    std::vector<std::pair<std::string, VariableId>> registers;
};
struct Checkpoint {
    cfg::BlockId block;
    uint32_t instruction = 0;
    StmtId statement;
};
struct Body {
    std::map<uint32_t, StmtId> source_checkpoints;
    std::map<uint32_t, Loop> loops;
    std::map<uint32_t, AsmLoop> asm_loops; // By the label's syntax node.
    std::vector<Checkpoint> checkpoints;
};
// Source-facing logical IR. All references are typed IDs; no expression is reparsed
// or resolved during solving or specialization. Runtime bodies remain in semantics.
struct Program {
    std::vector<Type> types{
        {}, {TypeKind::Void, {}, {}}, {TypeKind::Bool, {}, {}}, {TypeKind::MathInt, {}, {}}};
    std::vector<Expression> expressions{Expression{}};
    std::vector<Statement> statements{Statement{}};
    std::vector<Variable> variables{Variable{}};
    std::vector<Function> functions{Function{}};
    // Pure logical records have no semantic/runtime type or layout. Fields precede their
    // record type, so traversals are acyclic; the empty vector allocates nothing.
    std::vector<LogicalRecord> records;
    std::vector<LogicalEnum> enumerations;
    std::map<uint32_t, FunctionId> executables;
    std::map<uint32_t, Body> bodies;
    std::map<std::string, FunctionId> names;
    std::map<uint32_t, std::vector<sem::Argument>> call_arguments;
    // Direct, concrete calls to staged kernels, keyed by call syntax. A
    // template with concrete roots denotes exactly those checked instances.
    std::map<uint32_t, sem::FunctionId> staged_calls;
    std::map<uint32_t, std::vector<FunctionId>> staged_instances;
    // trigger(e) marks on a source quantifier (its outermost ExprId): the number of
    // binders it introduces and the marked terms, one multipattern. Hints only.
    struct Trigger {
        uint32_t binders = 0;
        std::vector<ExprId> terms;
    };
    std::map<uint32_t, Trigger> triggers;
    std::map<uint32_t, FunctionId> invariants;
    TypeId type(Type value);
    TypeId record(std::string name, std::vector<LogicalField> fields);
    TypeId enumeration(std::string name, std::vector<LogicalVariant> variants);
};
constexpr TypeId void_type{1}, bool_type{2}, math_type{3};
struct Callable {
    sem::TypeId signature;
    cfg::CallMode mode = cfg::CallMode::Read;
    sem::FunctionId closure;
    bool pointer = false;
};
inline std::optional<Callable> callable(sem::Types& types, sem::TypeId type) {
    if (!type || !types.valid(type)) {
        return std::nullopt;
    }
    const auto& t = types[type];
    if (t.kind == sem::TypeKind::Parameter) {
        auto contract = types.parameter(std::get<sem::ParameterId>(t.data)).callable;
        if (!contract) {
            return std::nullopt;
        }
        const auto& dynamic = types.dynamic(contract);
        return Callable{dynamic.callable_signature, dynamic.call_mode, {}, false};
    }
    if (t.kind == sem::TypeKind::Record && types.record(type).closure &&
        types.record(type).callable) {
        const auto& dynamic = types.dynamic(types.record(type).callable);
        return Callable{dynamic.callable_signature, dynamic.call_mode, types.record(type).closure,
                        false};
    }
    if (t.kind == sem::TypeKind::Function) {
        return Callable{type, cfg::CallMode::Read, {}, true};
    }
    return std::nullopt;
}
void collect(Compilation& compilation);
bool validate(const Program& program, sem::Types& types, Diagnostics& diagnostics);
}
}
#endif
