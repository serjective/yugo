#include "yugo/machine_code.h"
#include "yugo/backend.h"
#include <algorithm>
#include <llvm/MC/MCAsmInfo.h>
#include <llvm/MC/MCContext.h>
#include <llvm/MC/MCDisassembler/MCDisassembler.h>
#include <llvm/MC/MCInst.h>
#include <llvm/MC/MCInstrInfo.h>
#include <llvm/MC/MCRegisterInfo.h>
#include <llvm/MC/MCSubtargetInfo.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Object/ObjectFile.h>
#include <llvm/Object/SymbolSize.h>
#include <llvm/Support/Endian.h>
#include <llvm/Support/TargetSelect.h>
#include <mutex>
#include <stdexcept>

namespace yugo {
namespace {
struct Image {
    std::string text;
    std::map<std::string, uint64_t> offsets;
    std::vector<uint32_t> relocations;
};

template <class T> T take(llvm::Expected<T> value) {
    if (!value) {
        throw std::runtime_error(llvm::toString(value.takeError()));
    }
    return std::move(*value);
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
                    image.relocations.push_back(rel.getOffset() - offset);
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
    code.instructions.reserve(locations.size());
    for (uint32_t i = 0; i < bytes.size(); i += 4) {
        auto& op = code.instructions.emplace_back();
        auto span = locations[i / 4];
        if (!span.file && code.block_only) {
            continue;
        }
        code.location = span.file ? span : f.span;
        op.word = llvm::support::endian::read32le(bytes.data() + i);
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
    }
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
        for (auto offset : image.relocations) {
            if (!blocks_only || std::ranges::any_of(code.blocks, [&](const auto& b) {
                    return b.entry <= offset && offset < b.end;
                })) {
                throw std::runtime_error(
                    "unresolved ARM64 relocation at byte " + std::to_string(offset) +
                    " (use a leaf kernel or request only the asm blocks with :asm)");
            }
        }
        decode(code, image, f);
    } catch (const std::exception& e) {
        code.error = e.what();
    }
    return code;
}
} // namespace yugo
