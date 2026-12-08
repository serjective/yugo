#ifndef YUGO_METAPROGRAMMING_H
#define YUGO_METAPROGRAMMING_H
#include "yugo/cfg/raw.h"
#include "yugo/semantic.h"
#include <bit>
#include <functional>
#include <limits>
#include <unordered_set>

namespace yugo::meta {
using ConstantId = Id<struct ConstantTag>;
using ExpressionId = Id<struct ExpressionTag>;
using ExpansionId = Id<struct ExpansionTag>;
using AttributeId = Id<struct AttributeTag>;

struct Limits {
    uint64_t evaluation_steps = 1000000;
    uint64_t total_steps = 16000000;
    uint32_t depth = 64;
    size_t bytes = 16 * 1024 * 1024;
    uint64_t iterations = 65536;
    uint64_t instructions = 1000000;
    // The compilation totals (total_steps, bytes, iterations, instructions) are budgets per
    // this many parsed syntax nodes, and at least one budget: metaprogramming may grow with
    // the program but not past it, so separately valid modules also compile together.
    // Requests (evaluation_steps, depth) keep their fixed bounds. 0 disables the scaling.
    size_t nodes_per_budget = 65536;
};
inline Limits scaled_limits(Limits limits, size_t nodes) {
    if (!limits.nodes_per_budget || nodes <= limits.nodes_per_budget) {
        return limits;
    }
    auto scale = [&](auto total) {
        using T = decltype(total);
        auto product = static_cast<unsigned __int128>(total) * nodes / limits.nodes_per_budget;
        return product > std::numeric_limits<T>::max() ? std::numeric_limits<T>::max()
                                                       : static_cast<T>(product);
    };
    limits.total_steps = scale(limits.total_steps);
    limits.bytes = scale(limits.bytes);
    limits.iterations = scale(limits.iterations);
    limits.instructions = scale(limits.instructions);
    return limits;
}
struct Failure : std::runtime_error {
    SourceSpan span;
    std::vector<Label> trace;
    Failure(SourceSpan span, std::string message) : std::runtime_error(message), span(span) {}
};
// Immutable, typed, host-address-free constant data. Enum integer is its tag;
// floating equality/hash use bits, preserving signed zero and NaN payloads.
struct Value {
    sem::TypeId type;
    uint64_t integer = 0;
    double floating = 0;
    std::string text;
    BlobId blob;
    std::vector<ConstantId> elements;
    sem::TypeId type_value;
    // Opaque declaration provenance, preserved by copies but never exposed as fields.
    sem::TypeId declaration_owner = {};
    NodeId declaration = {};
    uint32_t member_index = 0;
    bool operator==(const Value& other) const {
        return type == other.type && integer == other.integer &&
               std::bit_cast<uint64_t>(floating) == std::bit_cast<uint64_t>(other.floating) &&
               text == other.text && blob == other.blob && elements == other.elements &&
               type_value == other.type_value && declaration_owner == other.declaration_owner &&
               declaration == other.declaration && member_index == other.member_index;
    }
};
enum class Op { Constant, Unary, Binary, Cast, Aggregate, Repeat, Field, Index, And, Or };
struct Expression {
    Op op = Op::Constant;
    sem::TypeId type;
    SourceSpan span;
    ConstantId constant;
    std::vector<ExpressionId> operands;
    cfg::Unary unary = cfg::Unary::Negate;
    cfg::Binary binary = cfg::Binary::Add;
    uint64_t index = 0;
    bool checked = true;
};
struct Declaration {
    NodeId syntax;
    sem::TypeId owner;
    enum class Status { Pending, Evaluating, Complete, Failed } status = Status::Pending;
    ConstantId value = {};
};
struct Report {
    uint64_t evaluation_steps = 0, evaluations = 0, cache_hits = 0;
    uint64_t iterations = 0, instructions = 0;
    size_t bytes = 0;
};
struct Expansion {
    NodeId source;
    std::vector<NodeId> bodies;
    std::vector<int64_t> iterations;
};
struct Attribute {
    NodeId schema, syntax;
    std::string name;
    std::vector<ConstantId> arguments;
};
struct Builder {
    sem::TypeId type;
    cfg::LocalId lifetime;
    std::vector<cfg::LocalId> fields;
};
enum class MapQuery { Count, Contains, GetCopy };
bool static_map_type(sem::Types& types, sem::TypeId type);

class State {
    std::deque<Value> values_{Value{}};
    std::unordered_multimap<size_t, ConstantId> values_by_hash_;
    std::deque<Expression> expressions_{Expression{}};
    std::unordered_set<uint32_t> validated_values_;
    unsigned active_requests_ = 0;
    uint64_t request_start_ = 0;

  public:
    // The three constant fields are the typed entry array, little-endian buckets and count.
    std::unordered_map<uint32_t, SourceSpan> static_maps;
    std::unordered_map<uint32_t, MapQuery> map_queries;
    BlobPool blobs;
    const std::string& text(const Value& value) const {
        return value.blob ? blobs.get(value.blob) : value.text;
    }
    Limits limits;
    Report report;
    std::unordered_map<std::string, Declaration> declarations;
    std::unordered_map<uint32_t, ConstantId> resolved;
    std::unordered_set<uint32_t> deferred_constants;
    std::unordered_map<uint32_t, Expansion> expansions;
    std::unordered_map<uint32_t, Builder> builders;
    std::unordered_map<std::string, NodeId> attribute_schemas;
    // `asm func` fragments by qualified name; a structured asm block expands them in place.
    std::unordered_map<std::string, NodeId> asm_fragments;
    std::unordered_map<uint32_t, std::vector<Attribute>> attributes;
    std::unordered_set<uint32_t> attributes_active;
    std::unordered_map<uint32_t, NodeId> builder_uses;
    std::unordered_map<uint32_t, cfg::Function<sem::TypeId>> functions;
    std::unordered_map<std::string, ConstantId> call_cache;
    const Value& operator[](ConstantId id) const {
        return values_.at(id.value);
    }
    const Expression& operator[](ExpressionId id) const {
        return expressions_.at(id.value);
    }
    bool valid(ConstantId id) const {
        return id && id.value < values_.size();
    }
    bool valid(ExpressionId id) const {
        return id && id.value < expressions_.size();
    }
    size_t constant_count() const {
        return values_.size() - 1;
    }
    void begin_request() {
        if (active_requests_++ == 0) {
            request_start_ = report.evaluation_steps;
        }
    }
    void end_request() {
        --active_requests_;
    }
    void step(SourceSpan span);
    void charge(size_t bytes, SourceSpan span);
    ConstantId intern(Value value, SourceSpan span);
    ExpressionId add(Expression expression);
    void validate(ConstantId value, sem::Types& types, SourceSpan origin);
    ConstantId evaluate(ExpressionId expression, sem::Types& types);
};
class Request {
    State& state_;

  public:
    explicit Request(State& state) : state_(state) {
        state_.begin_request();
    }
    ~Request() {
        state_.end_request();
    }
    Request(const Request&) = delete;
    Request& operator=(const Request&) = delete;
};
inline bool pure_operation(cfg::Op op, cfg::RawOp raw = cfg::RawOp::None) {
    if (op == cfg::Op::Raw) {
        return cfg::raw_bits(raw) || cfg::raw_float(raw) || raw == cfg::RawOp::MultiplyHigh;
    }
    switch (op) {
    case cfg::Op::CompileTimeQuery:
    case cfg::Op::Constant:
    case cfg::Op::Load:
    case cfg::Op::Move:
    case cfg::Op::Store:
    case cfg::Op::Drop:
    case cfg::Op::Unary:
    case cfg::Op::Binary:
    case cfg::Op::LaneUnary:
    case cfg::Op::LaneBinary:
    case cfg::Op::Cast:
    case cfg::Op::Call:
    case cfg::Op::Construct:
    case cfg::Op::ArrayRepeat:
    case cfg::Op::Variant:
    case cfg::Op::Tag:
    case cfg::Op::PlaceTag:
    case cfg::Op::ExtractPayload:
    case cfg::Op::Unpack:
    case cfg::Op::Assert:
    case cfg::Op::Trap:
        return true;
    default:
        return false;
    }
}
bool compile_only(sem::Types& types, sem::TypeId type);
bool constant_capable(sem::Types& types, sem::TypeId type, bool allow_parameters = false);
using QueryLoader = std::function<ConstantId(NodeId, const std::vector<ConstantId>&)>;
using FunctionLoader = std::function<const cfg::Function<sem::TypeId>&(sem::FunctionId)>;
ConstantId invoke(State& state, sem::Types& types, sem::FunctionId function,
                  const std::vector<ConstantId>& arguments, SourceSpan origin,
                  const FunctionLoader& load, const QueryLoader& query = {});
}
#endif
