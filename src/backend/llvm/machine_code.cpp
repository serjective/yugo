#include "yugo/machine_code.h"
#include "yugo/backend.h"
#include <algorithm>
#include <llvm/BinaryFormat/MachO.h>
#include <llvm/MC/MCAsmInfo.h>
#include <llvm/MC/MCContext.h>
#include <llvm/MC/MCDisassembler/MCDisassembler.h>
#include <llvm/MC/MCInst.h>
#include <llvm/MC/MCInstrInfo.h>
#include <llvm/MC/MCRegisterInfo.h>
#include <llvm/MC/MCSubtargetInfo.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Object/ELFObjectFile.h>
#include <llvm/Object/ObjectFile.h>
#include <llvm/Object/SymbolSize.h>
#include <llvm/Support/Endian.h>
#include <llvm/Support/MathExtras.h>
#include <llvm/Support/TargetSelect.h>
#include <mutex>
#include <set>
#include <stdexcept>

namespace yugo {
namespace {
enum class Fixup { Other, Panic, Page, Low };
struct Relocation {
    Fixup kind = Fixup::Other;
    std::string symbol;
    int64_t addend = 0;
};
struct Image {
    std::string text;
    std::map<std::string, uint64_t> offsets;
    std::map<uint32_t, Relocation> relocations;
};

template <class T> T take(llvm::Expected<T> value) {
    if (!value) {
        throw std::runtime_error(llvm::toString(value.takeError()));
    }
    return std::move(*value);
}

Relocation relocation(const llvm::object::ObjectFile& object, llvm::object::RelocationRef rel) {
    auto symbol = rel.getSymbol();
    if (symbol == object.symbol_end()) {
        return {};
    }
    const bool mach = object.isMachO();
    auto name = take(symbol->getName());
    const auto kind = rel.getType();
    if (!mach && !object.isELF()) {
        return {};
    }
    const auto addend = mach ? 0 : take(llvm::object::ELFRelocationRef(rel).getAddend());
    if (mach ? kind == llvm::MachO::ARM64_RELOC_BRANCH26 : kind == llvm::ELF::R_AARCH64_CALL26) {
        if ((!mach || name.consume_front("_")) && !addend &&
            (take(symbol->getFlags()) & llvm::object::SymbolRef::SF_Undefined) &&
            (name == "_yugo_rt_assert_failed" || name == "_yugo_rt_trap" ||
             name == "_yugo_rt_trap_string")) {
            return {Fixup::Panic, name.str()};
        }
    } else if (auto section = take(symbol->getSection()); section != object.section_end()) {
        auto section_name = take(section->getName());
        if (mach ? section_name == "__cstring" : section_name.starts_with(".rodata.str")) {
            if (mach ? kind == llvm::MachO::ARM64_RELOC_PAGE21
                     : kind == llvm::ELF::R_AARCH64_ADR_PREL_PG_HI21) {
                return {Fixup::Page, name.str(), addend};
            }
            if (mach ? kind == llvm::MachO::ARM64_RELOC_PAGEOFF12
                     : kind == llvm::ELF::R_AARCH64_ADD_ABS_LO12_NC) {
                return {Fixup::Low, name.str(), addend};
            }
        }
    }
    return {Fixup::Other, name.str(), addend};
}

Image read_object(llvm::StringRef bytes, const std::string& symbol) {
    Image image;
    auto object = take(llvm::object::ObjectFile::createObjectFile({bytes, "kernel.o"}));
    if (object->getArch() != llvm::Triple::aarch64 || !object->isLittleEndian()) {
        throw std::runtime_error("expected a little-endian ARM64 object");
    }
    for (const auto& [sym, size] : llvm::object::computeSymbolSizes(*object)) {
        if (take(sym.getName()) != symbol) {
            continue;
        }
        auto section = take(sym.getSection());
        if (section == object->section_end() || !section->isText() || !image.text.empty()) {
            throw std::runtime_error("invalid ARM64 text symbol " + symbol);
        }
        const auto offset = take(sym.getAddress()) - section->getAddress();
        auto text = take(section->getContents());
        if (!size || size > 1024 * 1024 || size % 4 || offset > text.size() ||
            size > text.size() - offset) {
            throw std::runtime_error("invalid ARM64 function extent for " + symbol);
        }
        image.text = text.substr(offset, size).str();
        for (auto other : object->sections()) {
            auto target = take(other.getRelocatedSection());
            if (other != *section && (target == object->section_end() || *target != *section)) {
                continue;
            }
            for (auto rel : other.relocations()) {
                if (rel.getOffset() - offset < size) {
                    const auto at = uint32_t(rel.getOffset() - offset);
                    if (!image.relocations.emplace(at, relocation(*object, rel)).second) {
                        image.relocations.at(at).kind = Fixup::Other;
                    }
                }
            }
        }
    }
    if (image.text.empty()) {
        throw std::runtime_error("no retained ARM64 text for " + symbol);
    }
    for (auto sym : object->symbols()) {
        auto name = take(sym.getName());
        if (name.consume_front("yugo_machine_") &&
            (take(sym.getFlags()) & llvm::object::SymbolRef::SF_Absolute)) {
            image.offsets.emplace(name.str(), take(sym.getValue()));
        }
    }
    return image;
}

unsigned register_number(llvm::StringRef name) {
    if (name == "FP") {
        return 29;
    }
    if (name == "LR") {
        return 30;
    }
    if (name == "SP" || name == "WSP") {
        return 31;
    }
    if (name == "XZR" || name == "WZR" || name == "xzr") {
        return 32;
    }
    unsigned n;
    if (!(name.consume_front("X") || name.consume_front("W") || name.consume_front("x")) ||
        name.getAsInteger(10, n) || n > 30) {
        throw std::runtime_error("unsupported ARM64 vector or special register " + name.str());
    }
    return n;
}

// Only an unconditional allocation at the entry can justify a frame-wide
// exception to memory equality. Never infer its size from a store offset.
// Accept LLVM's single fixed allocation and matching immediate restores.
void stack_adjustment(MachineCode& code, uint32_t offset, uint32_t word) {
    int32_t delta = 0;
    if ((word & 0xbf8003ff) == 0x910003ff) { // ADD/SUB SP, SP, #imm
        delta = ((word >> 10) & 4095) << (word & (1u << 22) ? 12 : 0);
        if (word & (1u << 30)) {
            delta = -delta;
        }
    } else if ((word & 0xffc003e0) == 0xa98003e0 || // STP pre-index
               (word & 0xffc003e0) == 0xa8c003e0) { // LDP post-index
        delta = llvm::SignExtend32<7>(word >> 15) * 8;
    } else if ((word & 0xffe00fe0) == 0xf8000fe0 || // STR pre-index
               (word & 0xffe00fe0) == 0xf84007e0) { // LDR post-index
        delta = llvm::SignExtend32<9>(word >> 12);
    }
    if (!offset && delta < 0 && delta % 16 == 0) {
        code.frame_size = uint32_t(-delta);
    } else if (delta <= 0 || uint32_t(delta) != code.frame_size) {
        throw std::runtime_error("unsupported ARM64 stack adjustment at byte " +
                                 std::to_string(offset));
    }
}

// A panic call needs relocations for its source file and message, too.
// Accept only adjacent ADRP/ADD pairs addressing those literal arguments
// in straight-line setup for an exact no-return BL. No such word may ever
// be fetched in a successful proof, even by branching into the setup.
std::set<uint32_t> panic_sites(MachineCode& code, const Image& image) {
    std::set<uint32_t> failures;
    const auto word = [&](uint32_t at) {
        return llvm::support::endian::read32le(image.text.data() + at);
    };
    for (const auto& [at, rel] : image.relocations) {
        if (at % 4 || rel.kind != Fixup::Panic || word(at) != 0x94000000) {
            continue;
        }
        failures.insert(at);
        code.panics.push_back({at, rel.symbol});
        for (auto i = at; i >= 4 && at - i < 64;) {
            i -= 4;
            const auto w = word(i);
            auto lo = image.relocations.find(i);
            if (lo == image.relocations.end()) {
                // Only MOVZ/MOVK and MOV register in the diagnostic setup.
                if ((w & 0x5f800000) == 0x52800000 || (w & 0x7fe0ffe0) == 0x2a0003e0) {
                    continue;
                }
                break;
            }
            const auto reg = w & 31;
            if (i < 4 || lo->second.kind != Fixup::Low || (reg != 0 && reg != 3) ||
                w != (0x91000000 | reg << 5 | reg)) {
                break;
            }
            auto hi = image.relocations.find(i - 4);
            if (hi == image.relocations.end() || hi->second.kind != Fixup::Page ||
                hi->second.symbol != lo->second.symbol || hi->second.addend != lo->second.addend ||
                word(i - 4) != (0x90000000 | reg)) {
                break;
            }
            failures.insert(i);
            i -= 4;
            failures.insert(i);
        }
    }
    return failures;
}

void decode(MachineCode& code, const Image& image, const mir::Function& f) {
    static std::once_flag once;
    std::call_once(once, [] { LLVMInitializeAArch64Disassembler(); });
    llvm::Triple triple("aarch64-unknown-linux-gnu");
    std::string error;
    auto target = llvm::TargetRegistry::lookupTarget(triple, error);
    if (!target) {
        throw std::runtime_error(error);
    }
    std::unique_ptr<llvm::MCRegisterInfo> regs(target->createMCRegInfo(triple));
    std::unique_ptr<llvm::MCInstrInfo> instructions(target->createMCInstrInfo());
    std::unique_ptr<llvm::MCSubtargetInfo> cpu(
        target->createMCSubtargetInfo(triple, "generic", ""));
    std::unique_ptr<llvm::MCAsmInfo> info(target->createMCAsmInfo(*regs, triple, {}));
    llvm::MCContext context(triple, info.get(), regs.get(), cpu.get());
    std::unique_ptr<llvm::MCDisassembler> dis(target->createMCDisassembler(*cpu, context));
    llvm::ArrayRef<uint8_t> bytes(reinterpret_cast<const uint8_t*>(image.text.data()),
                                  image.text.size());
    // Blocks need not be emitted in source order. Index by encoded offset
    // once, both for precise diagnostics and to reject overlapping markers.
    std::vector<SourceSpan> locations(bytes.size() / 4);
    for (size_t b = 0; b < code.blocks.size(); ++b) {
        const auto& source = f.asm_blocks.at(b);
        code.location = source.template_span;
        auto index = code.blocks[b].entry / 4;
        for (const auto& step : source.steps) {
            auto& span = locations.at(index++);
            if (span.file) {
                throw std::runtime_error("overlapping ARM64 asm blocks in emitted object");
            }
            span = source.line_spans.at(step.line);
        }
    }
    const auto failures = code.block_only ? std::set<uint32_t>{} : panic_sites(code, image);
    for (const auto& [offset, rel] : image.relocations) {
        const auto location = locations.at(offset / 4);
        if (location.file || (!code.block_only && !failures.contains(offset))) {
            code.location = location.file ? location : f.span;
            throw std::runtime_error("unresolved ARM64 relocation for " + rel.symbol + " at byte " +
                                     std::to_string(offset) +
                                     " (use a leaf kernel or request :asm)");
        }
    }
    code.instructions.reserve(locations.size());
    // LLVM may save FP/LR only on the cold assertion edge. Such a save
    // cannot justify a frame exemption on any returning execution. Delay
    // stack accounting until the end of each straight-line sequence.
    std::vector<uint32_t> stack_writes;
    auto finish_sequence = [&] {
        for (auto at : stack_writes) {
            stack_adjustment(code, at, code.instructions[at / 4].word);
        }
        stack_writes.clear();
    };
    for (uint32_t i = 0; i < bytes.size(); i += 4) {
        auto& op = code.instructions.emplace_back();
        auto span = locations[i / 4];
        if (!span.file && code.block_only) {
            continue;
        }
        code.location = span.file ? span : f.span;
        op.word = llvm::support::endian::read32le(bytes.data() + i);
        if (failures.contains(i)) {
            op.failure = true;
            stack_writes.clear();
            continue;
        }
        uint64_t size = 0;
        llvm::MCInst inst;
        if (dis->getInstruction(inst, size, bytes.slice(i, 4), i, llvm::nulls()) !=
                llvm::MCDisassembler::Success ||
            size != 4) {
            throw std::runtime_error("unmodelled ARM64 encoding at byte " + std::to_string(i));
        }
        const auto& desc = instructions->get(inst.getOpcode());
        const auto mnemonic = instructions->getName(inst.getOpcode());
        // Admit only base integer data processing, direct branches, ordinary
        // integer memory accesses and return via the link register.
        const auto group = (op.word >> 25) & 15;
        const bool branch = group == 10 || group == 11;
        const bool memory = (group & 5) == 4;
        if (op.word == 0xd65f03c0) {
            code.returns.push_back(i);
        } else if (desc.isCall() || (branch && !desc.isBranch()) || desc.isIndirectBranch() ||
                   (memory && ((op.word & (1u << 26)) || !(op.word & 0x30000000u))) ||
                   (!branch && !memory && group != 5 && group != 13 && group != 8 && group != 9)) {
            throw std::runtime_error("unsupported ARM64 instruction " + mnemonic.str() +
                                     " at byte " + std::to_string(i));
        }
        auto observe = [&](llvm::MCRegister reg, bool writes) {
            if (!reg) {
                return;
            }
            llvm::StringRef name(regs->getName(reg));
            if (name == "NZCV") {
                op.flags |= writes;
            } else {
                const auto n = register_number(name);
                if (writes && n < 32) {
                    op.definitions |= 1u << n;
                }
            }
        };
        for (unsigned j = 0; j < inst.getNumOperands(); ++j) {
            auto operand = inst.getOperand(j);
            if (operand.isReg()) {
                observe(operand.getReg(), j < desc.getNumDefs());
            }
        }
        for (auto reg : desc.implicit_defs()) {
            observe(reg, true);
        }
        if (!code.block_only && (op.definitions & (1u << 31))) {
            stack_writes.push_back(i);
        }
        if (branch) {
            finish_sequence();
        }
    }
    finish_sequence();
    code.location = f.span;
    if (!code.block_only && code.returns.empty()) {
        throw std::runtime_error("ARM64 kernel has no return via x30");
    }
}
} // namespace

MachineCode arm64_machine_code(const mir::Module& module, mir::FunctionId id,
                               const Sources& sources, bool blocks_only) {
    MachineCode code;
    code.block_only = blocks_only;
    if (!id || id.value >= module.functions.size()) {
        code.error = "invalid ARM64 machine proof root";
        return code;
    }
    const auto& f = module.functions.at(id.value);
    code.location = f.span;
    try {
        const auto symbol = (module.target.os == OperatingSystem::MacOS ? "_" : "") + f.symbol;
        auto build = [&](bool annotations) {
            BackendOptions options;
            options.optimization = 2;
            options.machine_root = id;
            options.machine_annotations = annotations;
            options.machine_abi = annotations ? nullptr : &code.abi;
            Diagnostics diagnostics;
            auto object = emit_llvm(module, sources, diagnostics, options);
            if (!object.success) {
                throw std::runtime_error("ARM64 object emission failed: " +
                                         diagnostics.render_text(sources));
            }
            return read_object(object.bytes, symbol);
        };
        auto image = build(false);
        auto marked = build(true);
        if (image.text != marked.text) {
            throw std::runtime_error("ARM64 allocation annotations changed the instruction bytes");
        }
        for (size_t b = 0; b < f.asm_blocks.size(); ++b) {
            const auto& source = f.asm_blocks[b];
            code.location = source.template_span;
            const auto prefix = std::to_string(b) + "_";
            const auto instances = prefix + "instance_";
            auto first = marked.offsets.lower_bound(instances);
            if (first == marked.offsets.end() || !first->first.starts_with(instances) ||
                (std::next(first) != marked.offsets.end() &&
                 std::next(first)->first.starts_with(instances))) {
                throw std::runtime_error("expected a single emitted copy of this ARM64 asm block");
            }
            auto offset = [&](std::string key) {
                auto it = marked.offsets.find(prefix + key);
                if (it == marked.offsets.end() || it->second > image.text.size() ||
                    it->second % 4) {
                    throw std::runtime_error("missing ARM64 asm " + key + " in emitted object");
                }
                return uint32_t(it->second);
            };
            auto& block = code.blocks.emplace_back();
            block.entry = offset("begin");
            block.end = offset("end");
            if (block.end < block.entry || block.end - block.entry != source.steps.size() * 4) {
                throw std::runtime_error(
                    "ARM64 asm needs exactly one instruction per structured step");
            }
            for (size_t i = 0; i < source.operands.size(); ++i) {
                const auto key = prefix + std::to_string(i) + "_";
                auto it = marked.offsets.lower_bound(key);
                if (it == marked.offsets.end() || !it->first.starts_with(key) ||
                    it->second != block.entry) {
                    throw std::runtime_error("missing allocated ARM64 asm operand " +
                                             std::to_string(i));
                }
                block.registers.push_back(register_number(it->first.substr(key.size())));
            }
        }
        code.location = f.span;
        decode(code, image, f);
    } catch (const std::exception& e) {
        code.error = e.what();
    }
    return code;
}
} // namespace yugo
