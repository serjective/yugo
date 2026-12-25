#ifndef YUGO_SYNTAX_H
#define YUGO_SYNTAX_H
#include "yugo/token.h"
#include <cassert>
#include <concepts>
#include <memory>
#include <memory_resource>
#include <type_traits>
#include <unordered_map>

namespace yugo {
using NodeId = Id<struct NodeTag>;
enum class NodeKind : uint8_t {
    Error,
    Type,
    Function,
    Closure,
    Capture,
    Parameter,
    Struct,
    Field,
    Enum,
    EnumCase,
    Protocol,
    GenericParameter,
    AssociatedType,
    AssociatedBinding,
    TypeMember,
    DynamicType,
    OpaqueResult,
    DynamicBinding,
    TypeConstraint,
    InferredArgument,
    Import,
    ModuleSafety,
    Attribute,
    AttributeDeclaration,
    Constant,
    Directive,
    Block,
    Binding,
    Global,
    If,
    While,
    For,
    Return,
    Break,
    Continue,
    Unsafe,
    Defer,
    ExpressionStatement,
    Assign,
    Name,
    Integer,
    Floating,
    String,
    Bytes,
    // "a \(x) b": children alternate String segments and expressions, starting and
    // ending with a (possibly empty) segment.
    Interpolation,
    Byte,
    Character,
    Boolean,
    Nil,
    Unary,
    Binary,
    Call,
    Argument,
    Member,
    Index,
    Tuple,
    Array,
    ArrayRepeat,
    Switch,
    // A switch arm: `children` holds one or more alternative patterns (none for
    // `default`), `pattern_guard` an optional `where` condition, `body` the statements.
    SwitchArm,
    Pattern,
    PatternWildcard,
    PatternBinding,
    PatternLiteral,
    PatternRange,
    PatternConstructor,
    PatternTuple,
    // Constructor argument: optional label in name, subpattern in operand.
    PatternField,
    PatternRest,
    ConditionList,
    // `case pattern = subject` or `let name = subject`: pattern in `lhs`, subject in `rhs`.
    PatternTest,
    Guard,
    Deinit,
    Contract,
    ProofBlock,
    Quantifier,
    // `await operand`; a tuple literal operand awaits its futures concurrently.
    Await,
    // `select { case [let name =] await future: body ... }`, biased to arm order.
    Select,
    SelectArm,
    Yield,
    // A labelled `from` entry: `children` are the result path segments (field names,
    // or tuple indices spelled as digits), `borrow_sources` the input source paths.
    BorrowComponent,
    IfExpression,
    SwitchExpression,
    Extension,
    Provide,
    ProvideBinding,
    ExtentBlock,
    Scratch,
    Handler,
    // Specification nodes must never become executable declarations.
    SpecModel,
    ModelState,
    ModelOperation,
    ModelNext,
    ModelPreserve,
    ModelOutcome,
    SpecRefinement,
    ModelBinding,
    ModelProjection,
    ModelTrace,
    ModelPredicate,
    Asm,
    AsmOperand,
    // A structured assembly block `asm(options) -> (results) { ... }`. `asm_options()` are
    // `.name` Member expressions, `asm_results()` are AsmRegister nodes, body() is an AsmBody.
    AsmBlock,
    // The statements of an asm block, of a fragment, or of a `const if` / `const for` inside
    // one: AsmRegister, AsmInstruction, AsmLabel, AsmCall, and If / For marked CompileTime
    // whose bodies are AsmBody again.
    AsmBody,
    // One register an asm block or fragment names. `op` tells its role: Let (input from
    // initializer()), Var (scratch, or initialised from initializer()), Arrow (a result,
    // typed by annotation()), Colon (a fragment's register or label parameter) or Const (a
    // fragment's compile-time parameter, typed by annotation()). `label` is the class word
    // written after the colon (`x`, `v`, `label`), empty for results and const parameters.
    // asm_pin() is the String naming a physical register.
    AsmRegister,
    // `name` is the mnemonic, `label` the condition written after a dot (`b.ne`), `children`
    // the operands: AsmReference, AsmImmediate, AsmMemory or AsmList.
    AsmInstruction,
    AsmLabel,
    // A bare word operand: a register, label, condition, shift word or Yugo value. operand()
    // is a Name node for the same token, `label` the view written after a dot (`16b`, `w`,
    // `d`), asm_lane() the index in brackets and asm_shift() the amount of `lsl #n`.
    AsmReference,
    // `#expression`; operand() is the expression.
    AsmImmediate,
    // `[base, offset...]`; `children` are the operands inside. op Bang marks `]!`.
    AsmMemory,
    // `{a.16b, b.16b}`; `children` are AsmReference nodes, asm_lane() the index after `}`.
    AsmList,
    // A fragment expansion `name(arguments)`: callee() is a Name or Member expression and
    // `children` are operands (an AsmImmediate for a bare constant expression).
    AsmCall,
    // `asm func name(parameters) { ... }`: `children` are AsmRegister parameters, body() an
    // AsmBody.
    AsmFragment,
    // gpu.native(.msl, template, participation: .lane, ...), children are AsmOperand.
    GpuNative,
    // A file-scope const if. condition() is an expression, body() is a DeclarationBlock
    // and else_body() is absent, another conditional or a DeclarationBlock.
    ConditionalDeclaration,
    // children are declarations in source order. This block introduces no scope.
    DeclarationBlock
};
enum NodeModifier : uint32_t {
    Public = 1u << 0,
    Private = 1u << 1,
    Internal = 1u << 2,
    Unsafe = 1u << 3,
    Safe = 1u << 4,
    Static = 1u << 5,
    CompileTime = 1u << 6,
    Mutating = 1u << 7,
    Consuming = 1u << 8,
    Noncopyable = 1u << 9,
    Scoped = 1u << 10,
    // Parameter conventions; `borrowing` before a declaration is parsed to be rejected.
    Borrowing = 1u << 11,
    Inout = 1u << 12,
    Async = 1u << 13,
    Specification = 1u << 14,
    Proof = 1u << 15,
    Ghost = 1u << 16,
    Out = 1u << 17,
    Immovable = 1u << 18,
    Suspend = 1u << 19,
    Package = 1u << 20,
    Become = 1u << 21,
    Stdcall = 1u << 22
};
inline constexpr uint32_t AccessModifiers = Public | Private | Internal | Package;
// 0 private (file), 1 internal (module, the default), 2 package, 3 public.
inline constexpr unsigned access_rank(uint32_t modifiers) {
    return modifiers & Private ? 0u : modifiers & Public ? 3u : modifiers & Package ? 2u : 1u;
}
inline constexpr bool exported_access(uint32_t modifiers) {
    return access_rank(modifiers) >= 2;
}
inline constexpr const char* access_word(uint32_t modifiers) {
    return access_rank(modifiers) == 3 ? "public" : "package";
}
// Facts fixed by the grammar or by recovery, each on the node kinds named. Modifier
// validation never sees them.
enum NodeMark : uint16_t {
    // The parser recovered from an error inside this node (a declaration, type, block,
    // switch, select, call, closure or literal): children may be missing, or a Member
    // has an empty name. Semantic checks stay silent about what could be missing.
    Recovered = 1u << 0,
    Mutable = 1u << 1,
    Optional = 1u << 2,
    Grouped = 1u << 3,
    // The generic bounds `?Sized` and `?Owned` (Type). Every relaxed bound, `?Movable`
    // included, also has op Question: this word has no free bit.
    Unsized = 1u << 4,
    MaybeScoped = 1u << 5,
    ValueParameter = 1u << 6,
    UnionLayout = 1u << 7,
    Conversion = 1u << 8,
    // Function `-> yields T`: the return type annotation is the element.
    Generator = 1u << 9,
    // Function, Closure or function Type with `from ()`: a scoped result declared to
    // depend on no input.
    EmptyDependencies = 1u << 10,
    Discarded = 1u << 11,
    Reflected = 1u << 12,
    CVariadic = 1u << 13,
    // Global: `static ... = zeroed`; there is no initializer child.
    Zeroed = 1u << 14,
    Negated = 1u << 15
};
template <class E>
concept NodeBits = std::same_as<E, NodeModifier> || std::same_as<E, NodeMark>;
template <NodeBits E> constexpr E operator|(E a, E b) {
    return E(std::underlying_type_t<E>(a) | std::underlying_type_t<E>(b));
}
template <NodeBits E> constexpr E operator&(E a, E b) {
    return E(std::underlying_type_t<E>(a) & std::underlying_type_t<E>(b));
}
template <NodeBits E> constexpr E operator~(E a) {
    return E(std::underlying_type_t<E>(~std::underlying_type_t<E>(a)));
}
template <NodeBits E> constexpr E& operator|=(E& a, E b) {
    return a = a | b;
}
// Modifiers and marks are separate words; combining them is always a mistake.
void operator|(NodeModifier, NodeMark) = delete;
void operator|(NodeMark, NodeModifier) = delete;
void operator&(NodeModifier, NodeMark) = delete;
void operator&(NodeMark, NodeModifier) = delete;

// Nodes and child lists live in independent pools. Accessors return IDs rather
// than references, so vector growth cannot invalidate a retained child handle.
class Node {
  public:
    NodeKind kind = NodeKind::Error;
    TokenKind op = TokenKind::End;
    NodeMark marks{};
    SourceSpan span;
    Atom name, label;
    // Byte offset in span.file of the token naming this node (a declared name,
    // parameter, field, case, member, binding, label or import), or 0 when it has
    // none: no name token can start a file.
    uint32_t name_offset = 0;
    Slice children, generics, attributes;
    Slice constraints;
    Slice contracts;
    NodeModifier modifiers{};
    Node() = default;
    Node(NodeKind kind, SourceSpan span) : kind(kind), span(span) {}
    NodeId annotation() const {
        return first_;
    }
    void set_annotation(NodeId id) {
        first_ = id;
    }
    NodeId grouped_type() const {
        assert(kind == NodeKind::Type && (marks & Grouped));
        return first_;
    }
    void set_grouped_type(NodeId id) {
        assert(kind == NodeKind::Type && (marks & Grouped));
        first_ = id;
    }
    NodeId dynamic_protocol() const {
        assert(kind == NodeKind::DynamicType || kind == NodeKind::OpaqueResult);
        return first_;
    }
    void set_dynamic_protocol(NodeId id) {
        assert(kind == NodeKind::DynamicType || kind == NodeKind::OpaqueResult);
        first_ = id;
    }
    NodeId initializer() const {
        return second_;
    }
    NodeId extended_type() const {
        assert(kind == NodeKind::Extension);
        return second_;
    }
    void set_extended_type(NodeId id) {
        assert(kind == NodeKind::Extension);
        second_ = id;
    }
    void set_initializer(NodeId id) {
        second_ = id;
    }
    NodeId return_type() const {
        assert(kind == NodeKind::Function || kind == NodeKind::Closure ||
               kind == NodeKind::ModelOperation || kind == NodeKind::ModelPredicate);
        return first_;
    }
    void set_return_type(NodeId id) {
        assert(kind == NodeKind::Function || kind == NodeKind::Closure ||
               kind == NodeKind::ModelOperation || kind == NodeKind::ModelPredicate);
        first_ = id;
    }
    Slice borrow_sources() const {
        return borrow_sources_;
    }
    void set_borrow_sources(Slice sources) {
        borrow_sources_ = sources;
    }
    Slice dependency_path() const {
        assert(kind == NodeKind::Name);
        return children;
    }
    void set_dependency_path(Slice path) {
        assert(kind == NodeKind::Name);
        children = path;
    }
    Slice captures() const {
        assert(kind == NodeKind::Closure || kind == NodeKind::Handler);
        return captures_;
    }
    void set_captures(Slice captures) {
        assert(kind == NodeKind::Closure || kind == NodeKind::Handler);
        captures_ = captures;
    }
    NodeId body() const {
        return second_;
    }
    void set_body(NodeId id) {
        second_ = id;
    }
    NodeId condition() const {
        return first_;
    }
    void set_condition(NodeId id) {
        first_ = id;
    }
    // A local declaration's recursive pattern. Simple bindings keep name/name_offset
    // and have no pattern, including compiler-generated declarations.
    NodeId binding_pattern() const {
        assert(kind == NodeKind::Binding);
        return third_;
    }
    void set_binding_pattern(NodeId id) {
        assert(kind == NodeKind::Binding);
        third_ = id;
    }
    // A for header's irrefutable pattern; simple names also retain name/name_offset.
    NodeId loop_pattern() const {
        assert(kind == NodeKind::For);
        return third_;
    }
    void set_loop_pattern(NodeId id) {
        assert(kind == NodeKind::For);
        third_ = id;
    }
    NodeId else_body() const {
        return third_;
    }
    void set_else_body(NodeId id) {
        third_ = id;
    }
    NodeId lhs() const {
        return first_;
    }
    void set_lhs(NodeId id) {
        first_ = id;
    }
    NodeId rhs() const {
        return second_;
    }
    void set_rhs(NodeId id) {
        second_ = id;
    }
    NodeId operand() const {
        return first_;
    }
    void set_operand(NodeId id) {
        first_ = id;
    }
    NodeId gpu_dialect() const {
        assert(kind == NodeKind::GpuNative);
        return first_;
    }
    void set_gpu_dialect(NodeId id) {
        assert(kind == NodeKind::GpuNative);
        first_ = id;
    }
    NodeId gpu_template() const {
        assert(kind == NodeKind::GpuNative);
        return second_;
    }
    void set_gpu_template(NodeId id) {
        assert(kind == NodeKind::GpuNative);
        second_ = id;
    }
    NodeId gpu_participation() const {
        assert(kind == NodeKind::GpuNative);
        return third_;
    }
    void set_gpu_participation(NodeId id) {
        assert(kind == NodeKind::GpuNative);
        third_ = id;
    }
    NodeId asm_template() const {
        assert(kind == NodeKind::Asm);
        return first_;
    }
    void set_asm_template(NodeId id) {
        assert(kind == NodeKind::Asm);
        first_ = id;
    }
    NodeId asm_register() const {
        assert(kind == NodeKind::AsmOperand);
        return second_;
    }
    void set_asm_register(NodeId id) {
        assert(kind == NodeKind::AsmOperand);
        second_ = id;
    }
    Slice asm_results() const {
        assert(kind == NodeKind::AsmBlock);
        return generics;
    }
    void set_asm_results(Slice results) {
        assert(kind == NodeKind::AsmBlock);
        generics = results;
    }
    Slice asm_options() const {
        assert(kind == NodeKind::AsmBlock);
        return constraints;
    }
    void set_asm_options(Slice options) {
        assert(kind == NodeKind::AsmBlock);
        constraints = options;
    }
    NodeId asm_pin() const {
        assert(kind == NodeKind::AsmRegister);
        return third_;
    }
    void set_asm_pin(NodeId id) {
        assert(kind == NodeKind::AsmRegister);
        third_ = id;
    }
    NodeId asm_lane() const {
        assert(kind == NodeKind::AsmReference || kind == NodeKind::AsmList);
        return second_;
    }
    void set_asm_lane(NodeId id) {
        assert(kind == NodeKind::AsmReference || kind == NodeKind::AsmList);
        second_ = id;
    }
    NodeId asm_shift() const {
        assert(kind == NodeKind::AsmReference);
        return third_;
    }
    void set_asm_shift(NodeId id) {
        assert(kind == NodeKind::AsmReference);
        third_ = id;
    }
    NodeId callee() const {
        return first_;
    }
    void set_callee(NodeId id) {
        first_ = id;
    }
    NodeId base() const {
        return first_;
    }
    void set_base(NodeId id) {
        first_ = id;
    }
    NodeId projected_base() const {
        assert(kind == NodeKind::TypeMember);
        return first_;
    }
    void set_projected_base(NodeId id) {
        assert(kind == NodeKind::TypeMember);
        first_ = id;
    }
    NodeId extent() const {
        return third_;
    }
    NodeId pattern_guard() const {
        assert(kind == NodeKind::SwitchArm);
        return third_;
    }
    void set_pattern_guard(NodeId id) {
        assert(kind == NodeKind::SwitchArm);
        third_ = id;
    }
    void set_extent(NodeId id) {
        third_ = id;
    }
    NodeId repeat_value() const {
        assert(kind == NodeKind::ArrayRepeat);
        return first_;
    }
    void set_repeat_value(NodeId id) {
        assert(kind == NodeKind::ArrayRepeat);
        first_ = id;
    }
    NodeId effects() const {
        assert(kind == NodeKind::Function || kind == NodeKind::Closure || kind == NodeKind::Type);
        return third_;
    }
    void set_effects(NodeId id) {
        assert(kind == NodeKind::Function || kind == NodeKind::Closure || kind == NodeKind::Type);
        third_ = id;
    }
    bool effect_declaration() const {
        return kind == NodeKind::Protocol && op == TokenKind::Identifier;
    }
    void set_effect_declaration() {
        assert(kind == NodeKind::Protocol);
        op = TokenKind::Identifier;
    }
    bool effect_parameter() const {
        return kind == NodeKind::GenericParameter && op == TokenKind::Identifier;
    }
    void set_effect_parameter() {
        assert(kind == NodeKind::GenericParameter);
        op = TokenKind::Identifier;
    }
    bool extent_parameter() const {
        return kind == NodeKind::GenericParameter && op == TokenKind::In;
    }
    void set_extent_parameter() {
        assert(kind == NodeKind::GenericParameter);
        op = TokenKind::In;
    }
    bool associated_effect() const {
        return (kind == NodeKind::AssociatedType || kind == NodeKind::AssociatedBinding) &&
               op == TokenKind::Identifier;
    }
    void set_associated_effect() {
        assert(kind == NodeKind::AssociatedType || kind == NodeKind::AssociatedBinding);
        op = TokenKind::Identifier;
    }
    bool owned_effect() const {
        return kind == NodeKind::Type && op == TokenKind::Consume;
    }
    void set_owned_effect() {
        assert(kind == NodeKind::Type);
        op = TokenKind::Consume;
    }
    bool evidence_capture() const {
        return kind == NodeKind::Capture && !second_;
    }

  private:
    friend class Ast;
    NodeId first_, second_, third_;
    Slice borrow_sources_;
    Slice captures_;
};
// The syntax pool holds every node of a compilation; keep the node compact.
static_assert(sizeof(Node) == 100);
class Ast {
  public:
    NodeId add(Node node);
    NodeId clone(NodeId root, size_t& remaining, unsigned depth = 0,
                 std::unordered_map<uint32_t, uint32_t>* map = nullptr);
    // Visits every non-null child exactly as clone() copies them: the three child
    // slots, then children, generics, attributes, constraints, contracts, borrow
    // sources and captures. Not in source order.
    template <class Visit> void for_each_child(NodeId id, Visit&& visit) const {
        const auto& node = (*this)[id];
        for (auto child : {node.first_, node.second_, node.third_}) {
            if (child) {
                visit(child);
            }
        }
        for (auto slice : {node.children, node.generics, node.attributes, node.constraints,
                           node.contracts, node.borrow_sources_, node.captures_}) {
            for (auto child : children(slice)) {
                visit(child);
            }
        }
    }
    Slice list(const std::vector<NodeId>& children);
    Node& operator[](NodeId id) {
        return nodes_.at(id.value);
    }
    const Node& operator[](NodeId id) const {
        return nodes_.at(id.value);
    }
    std::span<const NodeId> children(Slice slice) const {
        if (!slice.count) {
            return {};
        }
        return children_.at(slice.begin).first(slice.count);
    }
    std::span<const NodeId> children(NodeId id) const {
        return children((*this)[id].children);
    }
    size_t size() const {
        return nodes_.size();
    }
    std::vector<NodeId> declarations;
    bool has_verification = false;
    bool has_resources = false;
    // No allocation for programs without a model; set during parsing, not by a scan.
    bool has_models = false;

  private:
    std::vector<Node> nodes_{Node{}};
    // Child lists are immutable and keep their addresses during semantic expansion.
    // Slice.begin identifies a list, rather than an offset into a relocating vector.
    std::unique_ptr<std::pmr::monotonic_buffer_resource> child_storage_ =
        std::make_unique<std::pmr::monotonic_buffer_resource>();
    std::vector<std::span<const NodeId>> children_;
    size_t child_count_ = 0;
};
// Optional concrete-syntax facts for source tools. Byte offsets refer to the original
// source even when the parser splits a token (nested generic closers and &*).
// Normal compilation does not allocate these records or enlarge syntax nodes.
struct ParseLayout {
    struct Region {
        NodeId node;
        SourceSpan span;
        bool boundary = false;
    };
    struct Operator {
        SourceSpan span;
        bool binary = false;
    };
    std::vector<Region> regions;
    std::vector<SourceSpan> separators;
    std::vector<Operator> operators;
    std::vector<uint32_t> break_before;
};
void parse(const std::vector<Token>& tokens, const Sources& sources, Atoms& atoms, Ast& ast,
           Diagnostics& diagnostics, ParseLayout* layout = nullptr);
std::vector<std::string_view> contextual_words();
} // namespace yugo
#endif
