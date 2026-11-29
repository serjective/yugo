#include "yugo/backend.h"
#include <llvm/DebugInfo/Symbolize/Symbolize.h>
#include <llvm/Support/Error.h>

namespace yugo {
std::vector<SymbolizedFrame> symbolize(const std::filesystem::path& executable,
                                       const std::vector<uint64_t>& addresses, std::string& error) {
    llvm::symbolize::LLVMSymbolizer::Options options;
    options.Demangle = false;
    options.UseSymbolTable = true;
    options.PathStyle = llvm::DILineInfoSpecifier::FileLineInfoKind::AbsoluteFilePath;
    options.PrintFunctions = llvm::DILineInfoSpecifier::FunctionNameKind::LinkageName;
    llvm::symbolize::LLVMSymbolizer symbolizer(options);
    std::vector<SymbolizedFrame> frames;
    for (auto address : addresses) {
        auto inlined = symbolizer.symbolizeInlinedCode(
            executable.string(), {address, llvm::object::SectionedAddress::UndefSection});
        if (!inlined) {
            error = llvm::toString(inlined.takeError());
            frames.push_back({address, {}, {}, 0, 0, false});
            continue;
        }
        auto count = inlined->getNumberOfFrames();
        for (uint32_t i = 0; i < count; ++i) {
            const auto& info = inlined->getFrame(i);
            SymbolizedFrame frame;
            frame.address = address;
            if (info.FunctionName != llvm::DILineInfo::BadString) {
                frame.function = info.FunctionName;
            }
            if (info.FileName != llvm::DILineInfo::BadString) {
                frame.file = info.FileName;
                frame.line = info.Line;
                frame.column = info.Column;
            }
            frame.inlined = i + 1 < count;
            frames.push_back(std::move(frame));
        }
        if (!count) {
            frames.push_back({address, {}, {}, 0, 0, false});
        }
    }
    return frames;
}
}
