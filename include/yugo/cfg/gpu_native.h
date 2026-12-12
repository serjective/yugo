#ifndef YUGO_CFG_GPU_NATIVE_H
#define YUGO_CFG_GPU_NATIVE_H
#include "yugo/cfg.h"
#include <cctype>

namespace yugo::cfg {
struct GpuTemplateError {
    size_t offset, length;
    std::string message;
};

// A single bounded scan serves Collect, structural validation and emission.
// This checks the substitution boundary, not the semantics of arbitrary MSL.
// The author is responsible for hidden effects, participation and initialization.
inline std::optional<GpuTemplateError> gpu_template(const GpuNative& block,
                                                    std::string* expanded = nullptr) {
    using Error = GpuTemplateError;
    std::string_view text = block.text;
    if (text.size() > asm_template_limit ||
        std::count(text.begin(), text.end(), '\n') >= static_cast<ptrdiff_t>(asm_line_limit)) {
        return Error{0, 0, "GPU template exceeds 16384 bytes or 512 lines"};
    }
    if (block.names.empty() || block.names.size() > asm_operand_limit) {
        return Error{0, 0, "invalid GPU operand count"};
    }
    auto initial = [](unsigned char c) { return std::isalpha(c) || c == '_'; };
    auto part = [](unsigned char c) { return std::isalnum(c) || c == '_'; };
    for (size_t i = 0; i < block.names.size(); ++i) {
        const auto& name = block.names[i];
        if (name.empty() || !initial(name[0]) || !std::all_of(name.begin(), name.end(), part) ||
            std::find(block.names.begin(), block.names.begin() + i, name) !=
                block.names.begin() + i) {
            return Error{0, 0, "invalid or duplicate GPU operand name"};
        }
    }
    // A line splice even inside a comment can change which statements Metal sees.
    auto escape = text.find_first_of("\\\0", 0, 2);
    if (escape != text.npos) {
        return Error{escape, 1, "escapes are unavailable in GPU templates"};
    }
    bool used[asm_operand_limit]{};
    size_t depth = 0;
    for (size_t i = 0; i < text.size();) {
        auto begin = i;
        char ch = text[i++];
        if (ch == '/' && i < text.size() && text[i] == '/') {
            auto end = text.find_first_of("\r\n", i + 1);
            i = end == text.npos ? text.size() : end;
        } else if (ch == '/' && i < text.size() && text[i] == '*') {
            auto end = text.find("*/", i + 1);
            if (end == text.npos) {
                return Error{begin, 2, "unterminated GPU template comment"};
            }
            i = end + 2;
        } else if (ch == '{' || ch == '}') {
            if (i < text.size() && text[i] == ch) {
                if (ch == '{') {
                    ++depth;
                } else if (!depth) {
                    return Error{begin, 2, "closing brace escapes the GPU template"};
                } else {
                    --depth;
                }
                ++i;
                if (expanded) {
                    expanded->push_back(ch);
                }
                continue;
            }
            if (ch == '}') {
                return Error{begin, 1, "unmatched '}' in GPU template; use '}}' for a brace"};
            }
            auto end = text.find('}', i);
            if (end == text.npos) {
                return Error{begin, 1, "unclosed GPU placeholder; use '{{' for a brace"};
            }
            auto name = text.substr(i, end - i);
            auto found = std::find(block.names.begin(), block.names.end(), name);
            if (found == block.names.end()) {
                return Error{begin, end - begin + 1,
                             "unknown GPU operand '" + std::string(name.substr(0, 80)) + "'"};
            }
            auto index = found - block.names.begin();
            used[index] = true;
            if (expanded) {
                *expanded += "yugo_native_" + std::to_string(index);
            }
            i = end + 1;
            continue;
        } else if (ch == '#' || ch == '"' || ch == '\'') {
            return Error{begin, 1,
                         "directives and quoted literals are unavailable in GPU templates"};
        } else if (initial(ch)) {
            while (i < text.size() && part(text[i])) {
                ++i;
            }
            auto word = text.substr(begin, i - begin);
            if (word == "return" || word == "goto" || word == "discard_fragment" ||
                word == "threadgroup_barrier" || word == "simdgroup_barrier" || word == "device" ||
                word == "threadgroup" || word.starts_with("yugo_")) {
                return Error{begin, word.size(), "this construct is unavailable in a GPU template"};
            }
            if (block.participation == GpuParticipation::Lane &&
                (word.starts_with("simd_") || word.starts_with("quad_") ||
                 word.starts_with("simdgroup_"))) {
                return Error{begin, word.size(),
                             "use participation: .subgroup for lane communication"};
            }
        }
        if (expanded) {
            expanded->append(text.substr(begin, i - begin));
        }
    }
    if (depth) {
        return Error{0, 0, "unclosed scope in GPU template"};
    }
    for (size_t i = 0; i < block.names.size(); ++i) {
        if (!used[i]) {
            return Error{0, 0, "unused GPU operand '" + block.names[i] + "'"};
        }
    }
    return {};
}
} // namespace yugo::cfg
#endif
