#include "yugo/driver.h"
#include "yugo/json.h"
#include <charconv>
#include <unordered_map>

#ifndef YUGO_DEFAULT_DSYMUTIL
#define YUGO_DEFAULT_DSYMUTIL "dsymutil"
#endif

namespace yugo {
namespace {
std::optional<uint64_t> hex(std::string_view text) {
    if (!text.starts_with("0x")) {
        return {};
    }
    uint64_t value = 0;
    auto parsed = std::from_chars(text.data() + 2, text.data() + text.size(), value, 16);
    if (parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size()) {
        return {};
    }
    return value;
}
std::string frame_text(const SymbolizedFrame& symbol) {
    std::string text = symbol.function.empty() ? "<unknown>" : symbol.function;
    if (!symbol.file.empty()) {
        text += " at " + symbol.file + ":" + std::to_string(symbol.line) + ":" +
                std::to_string(symbol.column);
    }
    if (symbol.inlined) {
        text += " (inlined)";
    }
    return text;
}
}
std::optional<SourceSpan> locate_source(const Sources& sources, const std::string& file,
                                        uint32_t line, uint32_t column) {
    auto id = sources.find(file);
    if (!id) {
        std::error_code ec;
        auto wanted = std::filesystem::weakly_canonical(std::filesystem::absolute(file, ec), ec);
        for (uint32_t i = 1; !ec && i <= sources.size(); ++i) {
            auto candidate = std::filesystem::weakly_canonical(
                std::filesystem::absolute(sources.file(FileId{i}).name, ec), ec);
            if (!ec && candidate == wanted) {
                id = FileId{i};
                break;
            }
        }
    }
    return id ? sources.locate(id, line, column) : std::nullopt;
}
std::optional<CrashReport> read_crash_report(std::string_view json, std::string& error) {
    auto parsed = json::parse(json);
    if (!parsed.value || !parsed.value->is_object()) {
        error = parsed.value ? "crash report is not an object" : parsed.error;
        return {};
    }
    const auto& root = *parsed.value;
    if (root.integer_field("schemaVersion") != 1 || root.string_field("kind") != "yugo.crash") {
        error = "not a schemaVersion 1 yugo.crash report";
        return {};
    }
    CrashReport report;
    report.code = std::string(root.string_field("code").value_or(""));
    report.message = std::string(root.string_field("message").value_or(""));
    if (auto location = root.find("location"); location && location->is_object()) {
        report.file = std::string(location->string_field("file").value_or(""));
        report.line = static_cast<uint32_t>(location->integer_field("line").value_or(0));
        report.column = static_cast<uint32_t>(location->integer_field("column").value_or(0));
    }
    if (auto signal = root.find("signal"); signal && signal->is_object()) {
        report.signal = std::string(signal->string_field("name").value_or(""));
        report.fault = hex(signal->string_field("faultAddress").value_or("")).value_or(0);
    }
    report.thread = static_cast<uint64_t>(root.integer_field("thread").value_or(0));
    if (auto image = root.find("image"); image && image->is_object()) {
        report.image = std::string(image->string_field("path").value_or(""));
        report.identity = std::string(image->string_field("identity").value_or(""));
        report.slide = hex(image->string_field("slide").value_or("")).value_or(0);
    }
    auto frames = root.find("frames");
    if (!frames || !frames->is_array()) {
        error = "crash report has no frames";
        return {};
    }
    for (const auto& item : frames->items()) {
        auto pc = hex(item.string_field("pc").value_or(""));
        if (!pc) {
            error = "crash report frame has an invalid pc";
            return {};
        }
        report.frames.push_back({*pc, item.string_field("kind") == "fault", {}});
    }
    report.truncated = root.bool_field("truncated").value_or(false);
    return report;
}
bool symbolize_crash(CrashReport& report, std::filesystem::path executable,
                     const std::string& dsymutil, std::string& error) {
#ifdef YUGO_HAS_LLVM
    if (executable.empty()) {
        executable = report.image;
    }
    std::error_code ec;
    if (executable.empty() || !std::filesystem::exists(executable, ec)) {
        error = "the crashed executable is unavailable";
        return false;
    }
    auto bundle = std::filesystem::path(executable.string() + ".dSYM");
    if (host_operating_system() == OperatingSystem::MacOS && !std::filesystem::exists(bundle, ec)) {
        run_process({dsymutil.empty() ? YUGO_DEFAULT_DSYMUTIL : dsymutil, executable.string(), "-o",
                     bundle.string()},
                    120);
    }
    std::vector<uint64_t> addresses;
    for (const auto& frame : report.frames) {
        // Return addresses point after the call; look up the call itself.
        auto address = frame.pc - report.slide;
        addresses.push_back(frame.fault || !address ? address : address - 1);
    }
    auto symbols = symbolize(executable, addresses, error);
    size_t next = 0;
    for (size_t i = 0; i < report.frames.size(); ++i) {
        while (next < symbols.size() && symbols[next].address == addresses[i]) {
            report.frames[i].symbols.push_back(symbols[next++]);
            if (!report.frames[i].symbols.back().inlined) {
                break;
            }
        }
    }
    return error.empty();
#else
    (void)report;
    (void)executable;
    (void)dsymutil;
    error = "this compiler was built without LLVM and cannot symbolize";
    return false;
#endif
}
void name_crash_frames(CrashReport& report, const mir::Module& module) {
    std::unordered_map<std::string, std::string> names;
    std::unordered_map<std::string, std::string> bases;
    std::unordered_map<std::string, unsigned> counts;
    for (size_t i = 1; i < module.functions.size(); ++i) {
        const auto& function = module.functions[i];
        if (!function.external && !function.symbol.empty()) {
            names.emplace(function.symbol, function.name);
            names.emplace(function.symbol + ".step", function.name);
            auto dot = function.name.rfind('.', function.name.find('<'));
            auto base = dot == std::string::npos ? function.name : function.name.substr(dot + 1);
            bases[base] = function.name;
            ++counts[base];
        }
    }
    for (const auto& [base, count] : counts) {
        if (count == 1) {
            names.emplace(base, bases[base]);
        }
    }
    for (auto& frame : report.frames) {
        for (auto& symbol : frame.symbols) {
            if (auto found = names.find(symbol.function); found != names.end()) {
                symbol.function = found->second;
            }
        }
    }
}
std::string crash_frames_text(const CrashReport& report) {
    std::string out;
    size_t index = 0;
    for (size_t i = 0; i < report.frames.size();) {
        auto same = [&](size_t a, size_t b) { return report.frames[a].pc == report.frames[b].pc; };
        size_t repeat = 1;
        while (i + repeat < report.frames.size() && same(i, i + repeat)) {
            ++repeat;
        }
        const auto& frame = report.frames[i];
        char address[32];
        auto written = std::to_chars(address, address + sizeof address, frame.pc, 16);
        auto pc = "0x" + std::string(address, written.ptr);
        if (frame.symbols.empty()) {
            out += "#" + std::to_string(index) + " " + pc + "\n";
        }
        for (const auto& symbol : frame.symbols) {
            out += "#" + std::to_string(index) + " " + frame_text(symbol) + "\n";
        }
        if (repeat > 1) {
            out += "... the frame above repeats " + std::to_string(repeat - 1) + " more times\n";
        }
        index += repeat;
        i += repeat;
    }
    if (report.truncated) {
        out += "... the backtrace was truncated\n";
    }
    return out;
}
Diagnostic crash_diagnostic(const CrashReport& report, const Sources& sources, Severity severity) {
    Diagnostic diagnostic;
    diagnostic.severity = severity;
    diagnostic.code = report.code.empty() ? "R0001" : report.code;
    diagnostic.message = report.message.empty() ? "runtime failure" : report.message;
    // Resolve the fault only after the crashed process has stopped. A caller's
    // return address cannot reliably identify the overflowing function.
    if (report.code == "R0003" && !report.frames.empty() && report.frames.front().fault &&
        !report.frames.front().symbols.empty() &&
        !report.frames.front().symbols.front().function.empty()) {
        diagnostic.message += " in " + report.frames.front().symbols.front().function;
    } else if (severity == Severity::Note) {
        diagnostic.message = "backtrace of the runtime failure";
    }
    auto locate = [&](const std::string& file, uint32_t line, uint32_t column) {
        auto span = locate_source(sources, file, line, column);
        return span.value_or(SourceSpan{});
    };
    if (!report.file.empty()) {
        diagnostic.span = locate(report.file, report.line, report.column);
    }
    bool first = true;
    for (const auto& frame : report.frames) {
        for (const auto& symbol : frame.symbols) {
            if (symbol.file.empty()) {
                continue;
            }
            auto span = locate(symbol.file, symbol.line, symbol.column);
            if (!span.file) {
                continue;
            }
            if (first && !diagnostic.span.file) {
                diagnostic.span = span;
            } else if (!first || span != diagnostic.span) {
                if (diagnostic.labels.empty() || diagnostic.labels.back().span != span) {
                    auto caller = symbol.function.empty() ? "here" : symbol.function;
                    diagnostic.labels.push_back({span, "called from " + caller});
                }
            }
            first = false;
        }
        if (diagnostic.labels.size() >= 15) {
            break;
        }
    }
    if (!report.signal.empty()) {
        diagnostic.notes.push_back("signal " + report.signal);
    }
    if (report.code == "R0003") {
        diagnostic.notes.push_back("inspect native frames with --stack-usage=frames.json");
    }
    std::string frames = crash_frames_text(report);
    size_t start = 0;
    while (start < frames.size() && diagnostic.notes.size() < 15) {
        auto end = frames.find('\n', start);
        diagnostic.notes.push_back("frame " + frames.substr(start, end - start));
        start = end == std::string::npos ? frames.size() : end + 1;
    }
    if (start < frames.size()) {
        diagnostic.notes.push_back("further frames omitted");
    }
    return diagnostic;
}
}
