#include "interpret_asm.h"
#include "yugo/cfg/arm64_semantics.h"
#include "yugo/cfg/scalar_evaluation.h"
#include "yugo/cfg/x86_semantics.h"
#include <array>
#include <bit>

namespace yugo::mir::interpreter_detail {
namespace {
using cfg::ConcreteBits;
using cfg::ConcreteDomain;

// Registers, flags and memory for one run of a block. A register belongs to a block
// operand, or is a pinned machine register.
class Machine {
  public:
    Machine(Memory& memory, const cfg::AsmBlock& block, const AsmHost& host, bool ia32)
        : ia32_(ia32), memory_(memory), host_(host), general_(block.operands.size()),
          vector_(block.operands.size() * (block.uses_ymm ? 2 : 1), ConcreteBits{0, 128, 0, 0}) {}

    ConcreteDomain& domain() {
        return domain_;
    }
    size_t location(const cfg::AsmRegisterUse& use) const {
        return use.operand == cfg::asm_no_operand ? cfg::asm_operand_limit + use.pin.number
                                                  : use.operand;
    }
    void undefined_scan(const cfg::AsmRegisterUse& use, bool zero) {
        undefined_[location(use)] = zero ? cfg::x86_width(use.view) : 0;
    }
    bool parity() const {
        return parity_;
    }
    void set_parity(bool value) {
        parity_ = value;
    }
    ConcreteBits general(const cfg::AsmRegisterUse& use, unsigned overwritten = 0) {
        if (undefined_[location(use)] > overwritten) {
            host_.trap(span, "bsf/bsr left this register undefined on a zero source");
        }
        return use.operand != cfg::asm_no_operand ? general_[use.operand]
                                                  : pinned_general_[use.pin.number & 31];
    }
    void set_general(const cfg::AsmRegisterUse& use, ConcreteBits value) {
        undefined_[location(use)] = 0;
        (use.operand != cfg::asm_no_operand ? general_[use.operand]
                                            : pinned_general_[use.pin.number & 31]) = value;
    }
    ConcreteBits vector(const cfg::AsmRegisterUse& use) {
        return use.operand != cfg::asm_no_operand ? vector_[use.operand]
                                                  : pinned_vector_[use.pin.number & 31];
    }
    void set_vector(const cfg::AsmRegisterUse& use, ConcreteBits value) {
        (use.operand != cfg::asm_no_operand ? vector_[use.operand]
                                            : pinned_vector_[use.pin.number & 31]) = value;
    }
    bool n() const {
        return n_;
    }
    bool z() const {
        return z_;
    }
    bool c() const {
        return c_;
    }
    bool v() const {
        return v_;
    }
    void set_flags(bool n, bool z, bool c, bool v) {
        n_ = n;
        z_ = z;
        c_ = c;
        v_ = v;
    }
    void aligned(const ConcreteBits& address, unsigned bytes) {
        if (address.value % bytes) {
            host_.trap(span, "misaligned x86 assembly access requiring " + std::to_string(bytes) +
                                 "-byte alignment");
        }
    }
    ConcreteBits load(const ConcreteBits& address, unsigned bytes) {
        unsigned __int128 value = 0;
        for (unsigned done = 0; done < bytes;) {
            auto piece = piece_size(bytes - done);
            auto read = memory_.read_asm(located(address, done, piece, false), piece);
            if (read.address.region) {
                auto word = pointer(read);
                if (piece == bytes) {
                    word.width = static_cast<uint8_t>(bytes * 8);
                    return word;
                }
                read.integer = static_cast<uint64_t>(word.value);
            }
            value |= static_cast<unsigned __int128>(read.integer & cfg::scalar_mask(piece * 8))
                     << (done * 8);
            done += piece;
        }
        return {value, static_cast<uint8_t>(bytes * 8), 0, 0};
    }
    void store(const ConcreteBits& address, unsigned bytes, const ConcreteBits& value) {
        for (unsigned done = 0; done < bytes;) {
            auto piece = piece_size(bytes - done);
            Value written;
            written.integer =
                static_cast<uint64_t>(value.value >> (done * 8)) & cfg::scalar_mask(piece * 8);
            memory_.write(located(address, done, piece, true), piece_type(piece), written, true);
            done += piece;
        }
    }
    void branch(bool taken, uint32_t target) {
        if (taken) {
            target_ = target;
        }
    }
    std::optional<uint32_t> take_branch() {
        return std::exchange(target_, std::nullopt);
    }
    SourceSpan span;

    std::vector<ConcreteBits>& general_registers() {
        return general_;
    }
    std::vector<ConcreteBits>& vector_registers() {
        return vector_;
    }
    // The numeric address of a pointer value: the region's synthetic base plus the offset.
    ConcreteBits pointer(const Value& value) {
        if (!value.address.root && !value.address.region) {
            return {0, 64, 0, 0};
        }
        auto raw = memory_.raw(value.address);
        return {memory_.region_base(raw.region) + raw.offset, 64, raw.region, 0};
    }
    // The address of a span's first element, confined to the bytes the span views.
    ConcreteBits span_base(const Value& value, uint64_t element_bytes, bool writable) {
        auto raw = memory_.raw(value.address);
        if (!raw.region) {
            // An empty span over no storage: any access through it is out of bounds.
            extents_.push_back({0, 0, writable});
            return {0, 64, 0, static_cast<uint32_t>(extents_.size())};
        }
        auto first = raw.offset + value.span_offset * element_bytes;
        extents_.push_back({first, first + value.integer * element_bytes, writable});
        return {memory_.region_base(raw.region) + first, 64, raw.region,
                static_cast<uint32_t>(extents_.size())};
    }
    Address address_of(const ConcreteBits& word, TypeId pointee) {
        if (!word.region) {
            if (word.value) {
                host_.trap(span, "asm returns an address that points into no allocation");
            }
            return {};
        }
        return {{}, {}, word.region, offset_in(word), pointee};
    }

  private:
    static unsigned piece_size(unsigned remaining) {
        return remaining >= 8 ? 8 : remaining >= 4 ? 4 : remaining >= 2 ? 2 : 1;
    }
    static TypeId piece_type(unsigned bytes) {
        return builtin(bytes == 8   ? Builtin::U64
                       : bytes == 4 ? Builtin::U32
                       : bytes == 2 ? Builtin::U16
                                    : Builtin::U8);
    }
    uint64_t offset_in(const ConcreteBits& word) {
        // Outside the allocation this wraps to an offset no allocation has; the access
        // check then reports it.
        auto offset = static_cast<uint64_t>(word.value) - memory_.region_base(word.region);
        return ia32_ ? static_cast<uint32_t>(offset) : offset;
    }
    Address located(const ConcreteBits& address, unsigned delta, unsigned bytes, bool writing) {
        if (address.extent) {
            // A span register: the access must lie inside the span, not merely inside the
            // allocation the span views a part of.
            const auto& extent = extents_[address.extent - 1];
            auto at = address.region ? offset_in(address) + delta
                                     : static_cast<uint64_t>(address.value) + delta;
            if (at < extent.first || at > extent.last || bytes > extent.last - at) {
                host_.trap(span, "asm accesses memory outside the span its address came from");
            }
            if (writing && !extent.writable) {
                host_.trap(span, "asm stores through a read-only span");
            }
        }
        if (!address.region) {
            host_.trap(span, "asm accesses memory through a value that is not an address of an "
                             "allocation");
        }
        return {{}, {}, address.region, offset_in(address) + delta, builtin(Builtin::U8)};
    }

    bool ia32_;
    Memory& memory_;
    const AsmHost& host_;
    ConcreteDomain domain_;
    std::vector<ConcreteBits> general_, vector_;
    struct Extent {
        uint64_t first = 0, last = 0; // [first, last) byte offsets in the region
        bool writable = false;
    };
    std::vector<Extent> extents_;
    ConcreteBits pinned_general_[32] = {};
    ConcreteBits pinned_vector_[32] = {
        {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0},
        {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0},
        {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0},
        {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0},
        {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0},
        {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0}, {0, 128, 0, 0},
        {0, 128, 0, 0}, {0, 128, 0, 0}};
    std::array<uint8_t, cfg::asm_operand_limit + 32> undefined_{};
    bool parity_ = false;
    bool n_ = false, z_ = false, c_ = false, v_ = false;
    std::optional<uint32_t> target_;
};

// Values enter registers as the backend passes them: integers extended to 64 bits by their
// signedness, floats and vectors in the low bits of a vector register.
void enter(const Module& module, Machine& machine, uint32_t operand, TypeId type,
           const Value& value, const AsmHost& host) {
    const auto& types = module.types;
    auto kind = types[type].kind == TypeKind::Record
                    ? AsmRegisterClass::Vector
                    : asm_operand_class(types, type, module.target.architecture,
                                        module.target.cpu_features);
    if (kind == AsmRegisterClass::General) {
        if (types[type].kind == TypeKind::Pointer) {
            machine.general_registers()[operand] = machine.pointer(value);
            return;
        }
        if (types[type].kind == TypeKind::Span) {
            auto element = types.layout(types.span(type).element, module.target);
            machine.general_registers()[operand] =
                machine.span_base(value, element ? element->size : 1, types.span(type).writable);
            return;
        }
        auto scalar = types.numeric(type);
        auto bits = value.integer & cfg::scalar_mask(scalar.bits);
        if (scalar.is_signed && scalar.bits < 64 && (bits >> (scalar.bits - 1)) & 1) {
            bits |= ~cfg::scalar_mask(scalar.bits);
        }
        machine.general_registers()[operand] = {bits, 64, 0, 0};
        return;
    }
    unsigned __int128 packed[2] = {};
    if (types.floating(type)) {
        auto precision = types.numeric(type).precision;
        if (precision == 53) {
            packed[0] = std::bit_cast<uint64_t>(value.floating);
        } else if (precision == 24) {
            packed[0] = std::bit_cast<uint32_t>(static_cast<float>(value.floating));
        } else {
            host.trap(machine.span, "the interpreter passes no f16 value to assembly");
        }
    } else {
        auto element = types.array(types.record(type).fields[0].type).element;
        auto lane_bits = types.numeric(element).bits;
        const auto& lanes = value.elements.at(0).elements;
        for (size_t k = 0; k < lanes.size(); ++k) {
            uint64_t lane = lanes[k].integer;
            if (types.floating(element)) {
                lane = lane_bits == 64
                           ? std::bit_cast<uint64_t>(lanes[k].floating)
                           : std::bit_cast<uint32_t>(static_cast<float>(lanes[k].floating));
            }
            packed[k * lane_bits / 128] |=
                static_cast<unsigned __int128>(lane & cfg::scalar_mask(lane_bits))
                << (k * lane_bits % 128);
        }
    }
    machine.vector_registers()[operand] = {packed[0], 128, 0, 0};
    if (machine.vector_registers().size() > machine.general_registers().size()) {
        machine.vector_registers()[operand + machine.general_registers().size()] = {packed[1], 128,
                                                                                    0, 0};
    }
}
Value leave(const Module& module, Machine& machine, uint32_t operand, TypeId type,
            const AsmHost& host) {
    const auto& types = module.types;
    Value result;
    auto kind = types[type].kind == TypeKind::Record
                    ? AsmRegisterClass::Vector
                    : asm_operand_class(types, type, module.target.architecture,
                                        module.target.cpu_features);
    if (kind == AsmRegisterClass::General) {
        auto word = machine.general({operand, {}});
        if (types[type].kind == TypeKind::Pointer) {
            result.address = machine.address_of(word, types.pointer(type).element);
            return result;
        }
        result.integer =
            static_cast<uint64_t>(word.value) & cfg::scalar_mask(types.numeric(type).bits);
        return result;
    }
    auto packed = machine.vector_registers()[operand].value;
    if (types.floating(type)) {
        auto precision = types.numeric(type).precision;
        if (precision == 53) {
            result.floating = std::bit_cast<double>(static_cast<uint64_t>(packed));
        } else if (precision == 24) {
            result.floating = std::bit_cast<float>(static_cast<uint32_t>(packed));
        } else {
            host.trap(machine.span, "the interpreter takes no f16 value from assembly");
        }
        return result;
    }
    auto array = types.record(type).fields[0].type;
    auto element = types.array(array).element;
    auto lane_bits = types.numeric(element).bits;
    Value lanes;
    for (uint64_t k = 0; k < types.array(array).count; ++k) {
        Value lane;
        auto part =
            k * lane_bits < 128
                ? packed
                : machine.vector_registers()[operand + machine.general_registers().size()].value;
        auto bits =
            static_cast<uint64_t>(part >> (k * lane_bits % 128)) & cfg::scalar_mask(lane_bits);
        if (types.floating(element)) {
            lane.floating = lane_bits == 64 ? std::bit_cast<double>(bits)
                                            : std::bit_cast<float>(static_cast<uint32_t>(bits));
        } else {
            lane.integer = bits;
        }
        lanes.elements.push_back(std::move(lane));
    }
    result.elements.push_back(std::move(lanes));
    return result;
}
}

Value run_asm_block(const Module& module, Memory& memory, const Function& function,
                    const Instruction& instruction, const std::vector<Value>& inputs,
                    const AsmHost& host) {
    const auto& block = function.asm_blocks.at(instruction.integer);
    if (block.steps.empty() && !block.line_spans.empty() && block.segments.empty()) {
        return {}; // An empty block does nothing.
    }
    if (block.line_spans.empty()) {
        host.trap(instruction.span,
                  "the interpreter does not execute template assembly; an asm block "
                  "(`asm { ... }`) runs here");
    }
    if (module.target.architecture != Architecture::Arm64 && !is_x86(module.target.architecture)) {
        host.trap(instruction.span, "the interpreter has no asm model for this architecture");
    }
    Machine machine(memory, block, host, module.target.architecture == Architecture::X86);
    machine.span = instruction.span;
    // Writing operands take their types from the result: the one output, or a tuple of them.
    auto [reading, writing] = cfg::asm_arity(block);
    std::vector<TypeId> outputs;
    if (writing == 1) {
        outputs.push_back(function.locals[instruction.result.value].type);
    } else if (writing > 1) {
        for (const auto& field :
             module.types.record(function.locals[instruction.result.value].type).fields) {
            outputs.push_back(field.type);
        }
    }
    size_t input = 0;
    for (uint32_t k = 0; k < block.operands.size(); ++k) {
        auto direction = block.operands[k].direction;
        if (direction == cfg::AsmDirection::Sym) {
            host.trap(instruction.span, "the interpreter does not call through an asm sym operand");
        }
        if (cfg::asm_reads(direction)) {
            auto local = instruction.operands.at(input);
            enter(module, machine, k, function.locals[local.value].type, inputs.at(input), host);
            ++input;
        }
        if (module.target.architecture == Architecture::X86) {
            auto& reg = machine.general_registers()[k];
            reg.width = 32;
            reg.value &= UINT32_MAX;
        }
    }
    for (uint32_t pc = 0; pc < block.steps.size();) {
        const auto& step = block.steps[pc];
        machine.span = block.line_spans.at(step.line);
        host.tick(machine.span);
        cfg::AsmOutcome outcome = cfg::AsmOutcome::Unmodelled;
        try {
            outcome = is_x86(module.target.architecture)
                          ? cfg::x86_step(machine, block, step, module.target.architecture)
                          : cfg::arm64_step(machine, block, step);
        } catch (const MemoryError& error) {
            host.trap(machine.span, error.message);
        }
        if (outcome == cfg::AsmOutcome::Unmodelled) {
            if (is_x86(module.target.architecture)) {
                if (step.opcode < std::size(cfg::x86_instructions)) {
                    host.trap(machine.span,
                              cfg::x86_mxcsr_problem(cfg::x86_instructions[step.opcode]));
                }
                host.trap(machine.span, "unknown x86 assembly instruction");
            }
            host.trap(machine.span, "the interpreter has no model for this form of '" +
                                        std::string(cfg::arm64_mnemonic(
                                            static_cast<cfg::Arm64Opcode>(step.opcode))) +
                                        "'");
        }
        auto target = machine.take_branch();
        pc = target ? *target : pc + 1;
    }
    machine.span = instruction.span;
    Value result;
    std::vector<Value> written;
    size_t output = 0;
    for (uint32_t k = 0; k < block.operands.size(); ++k) {
        if (cfg::asm_writes(block.operands[k].direction)) {
            written.push_back(leave(module, machine, k, outputs.at(output++), host));
        }
    }
    if (written.size() == 1) {
        return written[0];
    }
    result.elements = std::move(written);
    return result;
}
}
