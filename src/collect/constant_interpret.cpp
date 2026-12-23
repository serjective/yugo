#include "yugo/cfg/lanes.h"
#include "yugo/cfg/scalar_evaluation.h"
#include "yugo/metaprogramming.h"
#include <optional>
#include <unordered_set>

namespace yugo::meta {
namespace {
class Evaluator {
    State& state_;
    sem::Types& types_;
    const FunctionLoader& load_;
    const QueryLoader& query_;
    std::unordered_set<std::string> active_;
    std::vector<Label> stack_;
    [[noreturn]] void fail(SourceSpan span, std::string message) {
        Failure failure(span, std::move(message));
        failure.trace.assign(stack_.begin(), stack_.begin() + std::min<size_t>(stack_.size(), 16));
        throw failure;
    }
    void tick(SourceSpan span) {
        try {
            state_.step(span);
        } catch (const Failure& failure) {
            fail(span, failure.what());
        }
    }

    // Replacing the current body avoids increasing depth along a tail-call chain.
    struct TailCall {
        sem::FunctionId callee;
        std::vector<ConstantId> arguments;
        SourceSpan span;
    };
    std::optional<TailCall> pending_tail_;

  public:
    Evaluator(State& state, sem::Types& types, const FunctionLoader& load, const QueryLoader& query)
        : state_(state), types_(types), load_(load), query_(query) {}
    ConstantId call(sem::FunctionId id, const std::vector<ConstantId>& arguments,
                    SourceSpan origin) {
        auto result = run(id, arguments, origin);
        while (pending_tail_) {
            auto next = std::move(*pending_tail_);
            pending_tail_.reset();
            result = run(next.callee, next.arguments, next.span);
        }
        return result;
    }
    ConstantId run(sem::FunctionId id, const std::vector<ConstantId>& arguments,
                   SourceSpan origin) {
        if (stack_.size() >= state_.limits.depth) {
            fail(origin, "compile-time call depth limit exceeded");
        }
        tick(origin);
        std::string key = std::to_string(id.value);
        for (auto argument : arguments) {
            if (!state_.valid(argument)) {
                fail(origin, "invalid compile-time call argument");
            }
            key += ":" + std::to_string(argument.value);
        }
        if (auto found = state_.call_cache.find(key); found != state_.call_cache.end()) {
            ++state_.report.cache_hits;
            return found->second;
        }
        if (!active_.insert(key).second) {
            fail(origin, "cycle in compile-time calls with identical arguments");
        }
        const auto& function = load_(id);
        if (function.external || function.blocks.size() < 2 ||
            arguments.size() != function.parameters.size() ||
            function.locals.size() <= function.parameters.size() ||
            !types_.valid(function.result)) {
            fail(origin, "invalid compile-time function body or argument count");
        }
        stack_.push_back({origin, "while evaluating '" + function.name + "'"});
        size_t scratch = function.locals.size() * sizeof(ConstantId);
        state_.charge(scratch, origin);
        struct Scratch {
            Report& report;
            size_t bytes;
            ~Scratch() {
                report.bytes -= bytes;
            }
        } release{state_.report, scratch};
        std::vector<ConstantId> locals(function.locals.size());
        for (size_t i = 0; i < arguments.size(); ++i) {
            state_.validate(arguments[i], types_, origin);
            if (state_[arguments[i]].type != function.parameters[i].type ||
                function.locals[i + 1].type != function.parameters[i].type ||
                function.parameters[i].convention != cfg::Convention::Owned) {
                fail(origin, "compile-time argument type mismatch");
            }
            locals.at(i + 1) = arguments[i];
        }
        auto get = [&](cfg::LocalId local, SourceSpan span) {
            if (!local || local.value >= locals.size() || !locals[local.value]) {
                fail(span, "compile-time use of unavailable storage");
            }
            return locals[local.value];
        };
        auto consume = [&](cfg::LocalId local) {
            auto type = function.locals.at(local.value).type;
            if (!types_.copyable(type) || types_.needs_drop(type)) {
                locals[local.value] = {};
            }
        };
        auto read = [&](const cfg::Place& place, SourceSpan span) {
            if (!place.base.is_local()) {
                fail(span, "runtime storage is unavailable at compile time");
            }
            auto current = get(place.base.local(), span);
            for (auto projection : place.projections) {
                tick(span);
                const auto& value = state_[current];
                if (projection.kind == cfg::ProjectionKind::Payload) {
                    if (types_[value.type].kind != sem::TypeKind::Enum ||
                        value.integer != projection.field) {
                        fail(span, "invalid constant enum payload access");
                    }
                    Value payload;
                    payload.type =
                        types_.enumeration(value.type).variants.at(projection.field).payload;
                    payload.elements = value.elements;
                    current = state_.intern(std::move(payload), span);
                    continue;
                }
                size_t index = projection.field;
                if (projection.kind == cfg::ProjectionKind::Index) {
                    auto subscript = state_[get(projection.index, span)];
                    if (subscript.type != types_.named("Int") ||
                        types_[value.type].kind != sem::TypeKind::Array) {
                        fail(span, "invalid constant index projection");
                    }
                    index = subscript.integer;
                } else if (projection.kind != cfg::ProjectionKind::Field) {
                    fail(span, "constant evaluation cannot dereference storage");
                }
                if (index >= value.elements.size()) {
                    fail(span, "constant index out of bounds");
                }
                current = value.elements[index];
            }
            return current;
        };
        auto write = [&](const cfg::Place& place, ConstantId incoming, SourceSpan span) {
            if (!place.base.is_local() || !place.base || place.base.value >= locals.size()) {
                fail(span, "invalid compile-time destination");
            }
            std::vector<std::pair<ConstantId, size_t>> parents;
            auto current = locals[place.base.value];
            for (auto projection : place.projections) {
                tick(span);
                if (!current) {
                    fail(span, "store through uninitialized aggregate");
                }
                size_t index = projection.field;
                if (projection.kind == cfg::ProjectionKind::Index) {
                    index = state_[get(projection.index, span)].integer;
                } else if (projection.kind != cfg::ProjectionKind::Field) {
                    fail(span, "invalid compile-time destination projection");
                }
                if (index >= state_[current].elements.size()) {
                    fail(span, "constant index out of bounds");
                }
                parents.emplace_back(current, index);
                current = state_[current].elements[index];
            }
            if (current && state_[current].type != state_[incoming].type) {
                fail(span, "compile-time projected store type mismatch");
            }
            for (auto parent = parents.rbegin(); parent != parents.rend(); ++parent) {
                auto value = state_[parent->first];
                value.elements[parent->second] = incoming;
                incoming = state_.intern(std::move(value), span);
            }
            if (state_[incoming].type != function.locals.at(place.base.value).type) {
                fail(span, "compile-time store type mismatch");
            }
            locals[place.base.value] = incoming;
        };
        cfg::BlockId block{1};
        ConstantId returned;
        bool done = false;
        while (!done) {
            if (!block || block.value >= function.blocks.size()) {
                fail(origin, "invalid compile-time block identity");
            }
            for (const auto& in : function.blocks[block.value].instructions) {
                tick(in.span);
                auto operand_id = [&](size_t index) {
                    if (index >= in.operands.size()) {
                        fail(in.span, "missing compile-time instruction operand");
                    }
                    return get(in.operands[index], in.span);
                };
                auto operand = [&](size_t index) { return state_[operand_id(index)]; };
                auto trap = [&](SourceSpan span, std::string message) {
                    fail(span, std::move(message));
                };
                Value result;
                if (in.result) {
                    if (in.result.value >= function.locals.size()) {
                        fail(in.span, "invalid compile-time result identity");
                    }
                    result.type = function.locals[in.result.value].type;
                }
                auto result_type = result.type;
                ConstantId direct;
                auto require = [&](bool condition, const char* message) {
                    if (!condition) {
                        fail(in.span, message);
                    }
                };
                size_t count = in.operands.size();
                bool has_result = true;
                switch (in.op) {
                case cfg::Op::Store:
                case cfg::Op::Unpack:
                    require(count == 1, "invalid compile-time operand count");
                    has_result = false;
                    break;
                case cfg::Op::Assert:
                    require(count == 1 || count == 3, "invalid compile-time operand count");
                    has_result = false;
                    break;
                case cfg::Op::Drop:
                case cfg::Op::Trap:
                    require(count == 0, "invalid compile-time operand count");
                    has_result = false;
                    break;
                case cfg::Op::Constant:
                case cfg::Op::Load:
                case cfg::Op::Move:
                case cfg::Op::PlaceTag:
                    require(count == 0, "invalid compile-time operand count");
                    break;
                case cfg::Op::Unary:
                case cfg::Op::LaneUnary:
                case cfg::Op::Cast:
                case cfg::Op::ArrayRepeat:
                case cfg::Op::Tag:
                case cfg::Op::ExtractPayload:
                    require(count == 1, "invalid compile-time operand count");
                    break;
                case cfg::Op::Binary:
                case cfg::Op::LaneBinary:
                    require(count == 2, "invalid compile-time operand count");
                    break;
                case cfg::Op::Call:
                    has_result = bool(in.result);
                    break;
                default:
                    break;
                }
                require(has_result == bool(in.result), "invalid compile-time result presence");
                if (has_result) {
                    require(types_.valid(result_type), "invalid compile-time result type");
                }
                switch (in.op) {
                case cfg::Op::CompileTimeQuery: {
                    if (!query_) {
                        fail(in.span, "compile-time query callback is unavailable");
                    }
                    std::vector<ConstantId> inputs;
                    for (auto input : in.operands) {
                        inputs.push_back(get(input, in.span));
                    }
                    direct = query_(NodeId{static_cast<uint32_t>(in.integer)}, inputs);
                    if (!state_.valid(direct)) {
                        fail(in.span, "compile-time query failed");
                    }
                    break;
                }
                case cfg::Op::Constant:
                    if (!in.result || !in.operands.empty()) {
                        fail(in.span, "invalid constant instruction");
                    }
                    if (static_map_type(types_, result_type)) {
                        direct = ConstantId{static_cast<uint32_t>(in.integer)};
                        require(state_.valid(direct) && state_[direct].type == result_type &&
                                    state_.static_maps.contains(direct.value),
                                "invalid static map identity");
                        break;
                    }
                    result.integer = in.integer;
                    result.floating =
                        types_.floating(result.type)
                            ? cfg::round_to_format(in.floating,
                                                   cfg::float_format_of(types_, result.type))
                            : in.floating;
                    if (types_.integer(result.type)) {
                        result.integer &= cfg::scalar_mask(types_.numeric(result.type).bits);
                    }
                    result.text = in.text;
                    result.blob = in.blob;
                    if (types_[result.type].kind == sem::TypeKind::TypeValue) {
                        result.type_value = sem::TypeId{static_cast<uint32_t>(in.integer)};
                        result.integer = 0;
                    }
                    break;
                case cfg::Op::Load:
                    direct = read(in.place, in.span);
                    break;
                case cfg::Op::PlaceTag: {
                    const auto& value = state_[read(in.place, in.span)];
                    require(types_[value.type].kind == sem::TypeKind::Enum &&
                                types_.integer(result_type),
                            "invalid constant enum tag types");
                    result.integer = value.integer;
                    break;
                }
                case cfg::Op::Move:
                    direct = read(in.place, in.span);
                    if (!in.place.projections.empty()) {
                        fail(in.span, "partial moves are unavailable");
                    }
                    locals[in.place.base.value] = {};
                    break;
                case cfg::Op::Store: {
                    auto value = operand_id(0);
                    write(in.place, value, in.span);
                    consume(in.operands[0]);
                    break;
                }
                case cfg::Op::Drop:
                    if (!in.place.base || !in.place.base.is_local() ||
                        !in.place.projections.empty() || in.place.base.value >= locals.size()) {
                        fail(in.span, "invalid constant drop");
                    }
                    if (in.drop_mode == cfg::DropMode::RequireLive) {
                        get(in.place.base.local(), in.span);
                    }
                    locals[in.place.base.value] = {};
                    break;
                case cfg::Op::Unary: {
                    auto value = operand(0);
                    require(value.type == result_type && in.unary >= cfg::Unary::Negate &&
                                in.unary <= cfg::Unary::Complement,
                            "invalid constant unary types or operation");
                    if (in.unary == cfg::Unary::Not) {
                        require(value.type == sem::builtin(mir::Builtin::Bool),
                                "logical not requires Bool");
                        result.integer = !value.integer;
                    } else if (in.unary == cfg::Unary::Complement) {
                        require(types_.integer(value.type), "complement requires integer");
                        result.integer =
                            ~value.integer & cfg::scalar_mask(types_.numeric(value.type).bits);
                    } else if (types_.floating(value.type)) {
                        result.floating = -value.floating;
                    } else {
                        require(types_.integer(value.type), "negation requires numeric type");
                        auto subtraction = in;
                        subtraction.binary = cfg::Binary::Subtract;
                        result = cfg::evaluate_scalar_binary(types_, subtraction, value.type,
                                                             Value{}, value, trap);
                    }
                    break;
                }
                case cfg::Op::Binary: {
                    auto left = operand(0), right = operand(1);
                    bool comparison =
                        in.binary >= cfg::Binary::Equal && in.binary <= cfg::Binary::GreaterEqual;
                    require(left.type == right.type &&
                                result_type ==
                                    (comparison ? sem::builtin(mir::Builtin::Bool) : left.type),
                            "invalid constant binary types");
                    require(in.binary >= cfg::Binary::Add && in.binary <= cfg::Binary::ShiftRight,
                            "invalid constant binary operation");
                    if (types_[left.type].kind == sem::TypeKind::TypeValue) {
                        if (in.binary != cfg::Binary::Equal && in.binary != cfg::Binary::NotEqual) {
                            fail(in.span, "invalid type-value operator");
                        }
                        result.integer = in.binary == cfg::Binary::Equal
                                             ? left.type_value == right.type_value
                                             : left.type_value != right.type_value;
                    } else {
                        require(types_.integer(left.type) || types_.floating(left.type) ||
                                    left.type == sem::builtin(mir::Builtin::Bool) ||
                                    left.type == sem::builtin(mir::Builtin::Char),
                                "binary operation requires scalar types");
                        require((left.type != sem::builtin(mir::Builtin::Bool) ||
                                 in.binary == cfg::Binary::Equal ||
                                 in.binary == cfg::Binary::NotEqual) &&
                                    (left.type != sem::builtin(mir::Builtin::Char) || comparison),
                                "invalid Bool or Char operation");
                        result =
                            cfg::evaluate_scalar_binary(types_, in, left.type, left, right, trap);
                    }
                    break;
                }
                case cfg::Op::LaneUnary:
                case cfg::Op::LaneBinary: {
                    require(types_[result_type].kind == sem::TypeKind::Record &&
                                types_.record(result_type).simd,
                            "invalid constant lane-wise result type");
                    auto lanes_type = types_.record(result_type).fields[0].type;
                    auto lane = types_.array(lanes_type).element;
                    require(!in.checked && (in.op == cfg::Op::LaneUnary
                                                ? cfg::lane_unary(types_, lane, in.unary, false)
                                                : cfg::lane_binary(types_, lane, in.binary, false)),
                            "invalid constant lane-wise operation");
                    std::vector<Value> inputs;
                    for (size_t i = 0; i < count; ++i) {
                        inputs.push_back(operand(i));
                        require(inputs[i].type == result_type || inputs[i].type == lane,
                                "invalid constant lane-wise operand types");
                    }
                    auto at = [&](size_t i, size_t k) {
                        return inputs[i].type == result_type
                                   ? state_[state_[inputs[i].elements.at(0)].elements.at(k)]
                                   : inputs[i];
                    };
                    Value lanes;
                    lanes.type = lanes_type;
                    for (uint64_t k = 0; k < types_.array(lanes_type).count.value; ++k) {
                        tick(in.span);
                        Value value;
                        if (in.op == cfg::Op::LaneBinary) {
                            value = cfg::evaluate_scalar_binary(types_, in, lane, at(0, k),
                                                                at(1, k), trap);
                        } else if (in.unary == cfg::Unary::Complement) {
                            value.integer =
                                ~at(0, k).integer & cfg::scalar_mask(types_.numeric(lane).bits);
                        } else if (types_.floating(lane)) {
                            value.floating = -at(0, k).floating;
                        } else {
                            auto subtraction = in;
                            subtraction.binary = cfg::Binary::Subtract;
                            value = cfg::evaluate_scalar_binary(types_, subtraction, lane, Value{},
                                                                at(0, k), trap);
                        }
                        value.type = lane;
                        lanes.elements.push_back(state_.intern(std::move(value), in.span));
                    }
                    result.elements.push_back(state_.intern(std::move(lanes), in.span));
                    break;
                }
                case cfg::Op::Cast: {
                    auto value = operand(0);
                    require(cfg::scalar_cast_allowed(types_, value.type, result_type),
                            "invalid constant cast types");
                    result =
                        cfg::evaluate_scalar_cast(types_, in, value.type, result_type, value, trap);
                    break;
                }
                case cfg::Op::Call: {
                    std::vector<ConstantId> inputs;
                    for (auto input : in.operands) {
                        inputs.push_back(get(input, in.span));
                    }
                    if (in.tail) {
                        pending_tail_ =
                            TailCall{sem::FunctionId{in.callee.value}, std::move(inputs), in.span};
                        break;
                    }
                    direct = call(sem::FunctionId{in.callee.value}, inputs, in.span);
                    for (auto input : in.operands) {
                        consume(input);
                    }
                    break;
                }
                case cfg::Op::Construct:
                case cfg::Op::Variant:
                    result.integer = in.op == cfg::Op::Variant ? in.variant : 0;
                    for (auto input : in.operands) {
                        result.elements.push_back(get(input, in.span));
                        consume(input);
                    }
                    break;
                case cfg::Op::ArrayRepeat: {
                    auto count = types_.array(result_type).count.value;
                    auto seed = operand_id(0);
                    if (count > state_.limits.bytes / sizeof(ConstantId)) {
                        fail(in.span, "compile-time repeated array exceeds memory limit");
                    }
                    for (uint64_t i = 0; i < count; ++i) {
                        tick(in.span);
                        result.elements.push_back(seed);
                    }
                    break;
                }
                case cfg::Op::Tag:
                    require(types_[operand(0).type].kind == sem::TypeKind::Enum &&
                                types_.integer(result_type),
                            "invalid constant enum tag types");
                    result.integer = operand(0).integer;
                    break;
                case cfg::Op::ExtractPayload: {
                    auto value = operand(0);
                    if (types_[value.type].kind != sem::TypeKind::Enum ||
                        value.integer != in.variant ||
                        types_.enumeration(value.type).variants.at(in.variant).payload !=
                            result_type) {
                        fail(in.span, "invalid constant enum tag");
                    }
                    result.elements = value.elements;
                    consume(in.operands[0]);
                    break;
                }
                case cfg::Op::Unpack: {
                    auto value = operand(0);
                    if (value.elements.size() != in.outputs.size()) {
                        fail(in.span, "constant unpack field count mismatch");
                    }
                    for (size_t i = 0; i < in.outputs.size(); ++i) {
                        require(in.outputs[i] && in.outputs[i].value < locals.size() &&
                                    function.locals[in.outputs[i].value].type ==
                                        state_[value.elements[i]].type,
                                "invalid constant unpack output");
                        locals.at(in.outputs[i].value) = value.elements[i];
                    }
                    consume(in.operands[0]);
                    break;
                }
                case cfg::Op::Raw: {
                    if (cfg::raw_float(in.raw)) {
                        // Host semantics: constants never see a GPU's flushing.
                        auto element = sem::TypeId{in.element_type.value};
                        require(types_.floating(element),
                                "operation is unavailable in compile-time evaluation");
                        auto format = cfg::float_format_of(types_, element);
                        if (in.raw == cfg::RawOp::FloatBits) {
                            result.integer = cfg::float_to_bits(operand(0).floating, format);
                        } else if (in.raw == cfg::RawOp::FloatFromBits) {
                            result.floating = cfg::float_from_bits(operand(0).integer, format);
                        } else {
                            double values[3] = {};
                            for (size_t i = 0; i < in.operands.size() && i < 3; ++i) {
                                values[i] = operand(i).floating;
                            }
                            result.floating = cfg::evaluate_scalar_float(in.raw, format, values[0],
                                                                         values[1], values[2]);
                        }
                        break;
                    }
                    if (in.raw == cfg::RawOp::MultiplyHigh) {
                        result.integer = static_cast<uint64_t>(
                            (static_cast<unsigned __int128>(operand(0).integer) *
                             operand(1).integer) >>
                            64);
                        break;
                    }
                    require(cfg::raw_bits(in.raw) && types_.integer(operand(0).type),
                            "operation is unavailable in compile-time evaluation");
                    bool rotate =
                        in.raw == cfg::RawOp::RotateLeft || in.raw == cfg::RawOp::RotateRight;
                    result.integer = cfg::evaluate_scalar_bits(in.raw, operand(0).integer,
                                                               types_.numeric(operand(0).type).bits,
                                                               rotate ? operand(1).integer : 0);
                    break;
                }
                case cfg::Op::Assert:
                    require(operand(0).type == sem::builtin(mir::Builtin::Bool),
                            "constant assertion requires Bool");
                    if (!operand(0).integer) {
                        fail(in.span, "compile-time assertion failed");
                    }
                    break;
                case cfg::Op::Trap:
                    fail(in.span, "compile-time trap");
                default:
                    fail(in.span, "operation is unavailable in compile-time evaluation");
                }
                if (pending_tail_) {
                    break;
                }
                if (in.result) {
                    result.type = result_type;
                    if (direct && state_[direct].type != result_type) {
                        fail(in.span, "compile-time instruction result type mismatch");
                    }
                    locals[in.result.value] =
                        direct ? direct : state_.intern(std::move(result), in.span);
                    state_.validate(locals[in.result.value], types_, in.span);
                }
            }
            if (pending_tail_) {
                break;
            }
            auto terminator = function.blocks[block.value].terminator;
            tick(terminator.span);
            switch (terminator.kind) {
            case cfg::TermKind::Jump:
                block = terminator.first;
                break;
            case cfg::TermKind::Branch:
                if (state_[get(terminator.value, terminator.span)].type !=
                    sem::builtin(mir::Builtin::Bool)) {
                    fail(terminator.span, "constant branch requires Bool");
                }
                block = state_[get(terminator.value, terminator.span)].integer ? terminator.first
                                                                               : terminator.second;
                break;
            case cfg::TermKind::Return:
                if (terminator.value) {
                    returned = get(terminator.value, terminator.span);
                }
                done = true;
                break;
            default:
                fail(terminator.span, "compile-time evaluation reached unreachable control flow");
            }
        }
        if (pending_tail_) {
            stack_.pop_back();
            active_.erase(key);
            return {};
        }
        if (returned ? state_[returned].type != function.result
                     : function.result != sem::builtin(mir::Builtin::Void)) {
            fail(origin, "compile-time return type mismatch");
        }
        stack_.pop_back();
        active_.erase(key);
        state_.charge(key.size() + 64, origin);
        state_.call_cache.emplace(std::move(key), returned);
        return returned;
    }
};
} // namespace
ConstantId invoke(State& state, sem::Types& types, sem::FunctionId function,
                  const std::vector<ConstantId>& arguments, SourceSpan origin,
                  const FunctionLoader& load, const QueryLoader& query) {
    Request request(state);
    ++state.report.evaluations;
    try {
        return Evaluator(state, types, load, query).call(function, arguments, origin);
    } catch (const std::out_of_range&) {
        throw Failure(origin, "malformed compile-time IR identity");
    } catch (const std::bad_variant_access&) {
        throw Failure(origin, "malformed compile-time IR type");
    }
}
} // namespace yugo::meta
