#include "yugo/backend.h"
#include <llvm/Object/Archive.h>
#include <llvm/Object/ELF.h>
#include <llvm/Support/MemoryBuffer.h>
#include <unordered_set>

namespace yugo {
namespace {
using namespace llvm::ELF;
using Object = llvm::object::ELFFile<llvm::object::ELF64LE>;
struct ArchiveCheck {
    const TargetInfo& target;
    std::string marker;
    std::unordered_set<std::string> definitions;
    size_t remaining = 1u << 20;

    std::string member(llvm::StringRef bytes) {
        auto file = Object::create(bytes);
        if (!file) {
            return llvm::toString(file.takeError());
        }
        const auto& header = file->getHeader();
        unsigned machine = target.architecture == Architecture::Arm64    ? EM_AARCH64
                           : target.architecture == Architecture::X86_64 ? EM_X86_64
                                                                         : EM_RISCV;
        if (!header.checkMagic() || header.getFileClass() != ELFCLASS64 || !file->isLE() ||
            header.e_type != ET_REL || header.e_machine != machine) {
            return "expected a relocatable ELF64 object for " + target.triple;
        }
        auto sections = file->sections();
        if (!sections) {
            return llvm::toString(sections.takeError());
        }
        for (const auto& table : *sections) {
            if (table.sh_type != SHT_SYMTAB) {
                continue;
            }
            auto names = file->getStringTableForSymtab(table, *sections);
            if (!names) {
                return llvm::toString(names.takeError());
            }
            auto symbols = file->symbols(&table);
            if (!symbols) {
                return llvm::toString(symbols.takeError());
            }
            if (symbols->size() > remaining) {
                return "too many runtime archive symbols";
            }
            remaining -= symbols->size();
            for (const auto& symbol : *symbols) {
                auto index = symbol.st_shndx;
                if (index == SHN_UNDEF || symbol.getBinding() == STB_LOCAL) {
                    continue;
                }
                if (symbol.st_name >= names->size()) {
                    return "invalid runtime symbol name offset";
                }
                // Bound name scans even when many symbols share a long string-table suffix.
                auto name = names->substr(symbol.st_name, 257);
                if (!name.starts_with("_yugo_rt_")) {
                    continue;
                }
                auto end = name.find('\0');
                if (end == llvm::StringRef::npos) {
                    return "runtime symbol exceeds 256 bytes";
                }
                auto text = name.take_front(end).str();
                auto entry = runtime_export(text);
                if (!entry && text != marker) {
                    if (name.starts_with("_yugo_rt_abi_")) {
                        return "incompatible runtime marker '" + text + "', expected " + marker;
                    }
                    continue;
                }
                if (symbol.getBinding() != STB_GLOBAL || index >= sections->size() ||
                    !definitions.insert(text).second) {
                    return "expected one strong definition of '" + text + "'";
                }
                const auto& section = (*sections)[index];
                auto flags = section.sh_flags;
                auto size = entry ? entry->size : 0;
                if (!(flags & SHF_ALLOC) || (flags & SHF_TLS) ||
                    symbol.st_value >= section.sh_size ||
                    symbol.st_size > section.sh_size - symbol.st_value ||
                    (size ? (symbol.getType() != STT_OBJECT || symbol.st_size != size ||
                             !(flags & SHF_WRITE) || section.sh_addralign < entry->alignment ||
                             symbol.st_value % entry->alignment != 0)
                          : (symbol.getType() != STT_FUNC || !(flags & SHF_EXECINSTR) ||
                             section.sh_type != SHT_PROGBITS))) {
                    return "incompatible runtime definition of '" + text + "'";
                }
                if (section.sh_type != SHT_NOBITS) {
                    auto contents = file->getSectionContents(section);
                    if (!contents) {
                        return llvm::toString(contents.takeError());
                    }
                }
            }
        }
        return {};
    }
};
} // namespace

bool validate_runtime_archive(const TargetInfo& target, const std::string& path,
                              Diagnostics& diagnostics) {
    auto fail = [&](std::string problem) {
        diagnostics.error("E0858", {}, "runtime archive '" + path + "': " + problem);
        return false;
    };
    std::string error;
    auto bytes = read_file(path, error, 256u << 20);
    if (!bytes) {
        return fail(error);
    }
    auto archive = llvm::object::Archive::create(llvm::MemoryBufferRef(*bytes, path));
    if (!archive) {
        return fail(llvm::toString(archive.takeError()));
    }
    if ((*archive)->isThin()) {
        return fail("use a regular static archive with embedded objects");
    }
    ArchiveCheck check{target, runtime_abi_symbol(target), {}};
    llvm::Error err = llvm::Error::success();
    size_t count = 0;
    std::string problem;
    for (const auto& child : (*archive)->children(err)) {
        if (++count > 65536) {
            problem = "too many members";
            break;
        }
        auto member = child.getMemoryBufferRef();
        if (!member) {
            problem = llvm::toString(member.takeError());
            break;
        }
        problem = check.member(member->getBuffer());
        if (!problem.empty()) {
            break;
        }
    }
    if (err) {
        return fail(llvm::toString(std::move(err)));
    }
    if (!problem.empty()) {
        return fail("member " + std::to_string(count) + ": " + problem);
    }
    if (!check.definitions.contains(check.marker)) {
        return fail("missing ABI marker '" + check.marker + "'");
    }
    for (auto entry : runtime_exports()) {
        if (target.allows(entry.feature) &&
            !check.definitions.contains(std::string(entry.symbol))) {
            return fail("capability '" + std::string(runtime_feature_name(entry.feature)) +
                        "' requires '" + std::string(entry.symbol) + "'");
        }
    }
    return true;
}
} // namespace yugo
