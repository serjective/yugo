#include "yugo/native_debugger.h"
#include <cstring>
#include <fstream>
#include <lldb/API/LLDB.h>
#include <mutex>
#include <sstream>
#include <unordered_map>

namespace yugo::debug {
namespace {
constexpr size_t frame_limit = 4096;
constexpr int step_limit = 16;
constexpr const char* trap_symbols[] = {"_yugo_rt_trap", "_yugo_rt_trap_string"};
constexpr const char* debug_break_symbol = "_yugo_sys_debug_break";

bool visible(const mir::Local& local) {
    switch (local.origin) {
    case mir::LocalOrigin::Source:
    case mir::LocalOrigin::Parameter:
    case mir::LocalOrigin::Capture:
        return !local.name.empty();
    case mir::LocalOrigin::Synthesized:
        return !local.name.empty() && local.name.front() != '$';
    case mir::LocalOrigin::Temporary:
        return false;
    }
    return false;
}
class ProcessMemory final : public TargetMemory {
  public:
    static constexpr uint64_t overlay_base = 0xfff0000000000000ull;
    lldb::SBProcess process;
    lldb::SBTarget target;
    std::vector<uint8_t> overlay;

    bool read(uint64_t address, void* output, size_t size) override {
        if (!size) {
            return true;
        }
        if (address >= overlay_base) {
            auto offset = address - overlay_base;
            if (offset > overlay.size() || size > overlay.size() - offset) {
                return false;
            }
            std::memcpy(output, overlay.data() + offset, size);
            return true;
        }
        lldb::SBError error;
        auto done = process.ReadMemory(address, output, size, error);
        return error.Success() && done == size;
    }
    std::string symbol(uint64_t address) override {
        auto symbol = target.ResolveLoadAddress(address).GetSymbol();
        auto name = symbol.IsValid() ? symbol.GetName() : nullptr;
        return name ? name : "";
    }
    uint64_t stash(const std::vector<uint8_t>& bytes) {
        overlay.resize((overlay.size() + 15) / 16 * 16);
        auto address = overlay_base + overlay.size();
        overlay.insert(overlay.end(), bytes.begin(), bytes.end());
        return address;
    }
};
std::string read_file(const std::filesystem::path& path) {
    std::ifstream in(path, std::ios::binary);
    std::ostringstream text;
    text << in.rdbuf();
    return text.str();
}
void initialize_lldb() {
    static std::once_flag once;
    std::call_once(once, [] { lldb::SBDebugger::Initialize(); });
}
}

struct NativeDebugger::Impl {
    NativeLaunchOptions options;
    std::unique_ptr<Compilation> compilation;
    std::optional<mir::LayoutTable> layouts;
    std::unordered_map<std::string, mir::FunctionId> functions;
    lldb::SBDebugger debugger;
    lldb::SBTarget target;
    lldb::SBProcess process;
    ProcessMemory memory;
    std::filesystem::path executable, output_path, error_path;
    std::vector<Breakpoint> breakpoints; // Index = id - 1; replaced entries are cleared.
    std::vector<lldb::SBBreakpoint> native_breakpoints;
    std::vector<lldb::break_id_t> trap_breakpoints;
    lldb::break_id_t debug_break = LLDB_INVALID_BREAK_ID;
    SessionState state = SessionState::Idle;
    std::optional<StopInfo> stop;
    std::optional<ExitInfo> exit;
    std::string trap_message;
    uint64_t epoch = 0;
    std::unordered_map<uint32_t, std::vector<uint32_t>> yugo_frames;

    ~Impl() {
        kill();
        if (debugger.IsValid()) {
            lldb::SBDebugger::Destroy(debugger);
        }
    }
    void kill() {
        if (process.IsValid() && process.GetState() != lldb::eStateExited &&
            process.GetState() != lldb::eStateDetached) {
            process.Kill();
        }
    }
    const mir::Module& module() const {
        return compilation->module;
    }
    std::optional<mir::FunctionId> function_of(lldb::SBFrame frame) const {
        auto symbol = frame.GetSymbol();
        auto name = symbol.IsValid() ? symbol.GetName() : nullptr;
        if (!name) {
            return {};
        }
        auto found = functions.find(name);
        return found != functions.end() ? std::optional(found->second) : std::nullopt;
    }
    lldb::SBThread thread_by_id(uint32_t id) {
        for (uint32_t i = 0; i < process.GetNumThreads(); ++i) {
            auto thread = process.GetThreadAtIndex(i);
            if (thread.GetIndexID() == id + 1) {
                return thread;
            }
        }
        return {};
    }
    const std::vector<uint32_t>& frames_of(lldb::SBThread thread) {
        auto id = thread.GetIndexID() - 1;
        if (auto found = yugo_frames.find(id); found != yugo_frames.end()) {
            return found->second;
        }
        std::vector<uint32_t> result;
        auto count = std::min<uint32_t>(thread.GetNumFrames(), frame_limit);
        for (uint32_t i = 0; i < count; ++i) {
            if (function_of(thread.GetFrameAtIndex(i))) {
                result.push_back(i);
            }
        }
        return yugo_frames.emplace(id, std::move(result)).first->second;
    }
    uint64_t frame_id(uint32_t thread, size_t index) const {
        return (epoch << 24) | (uint64_t{thread} << 14) | index;
    }
    std::optional<std::pair<lldb::SBFrame, mir::FunctionId>> decode(uint64_t id,
                                                                    std::string& error) {
        if (state != SessionState::Stopped) {
            error = "the program is not stopped";
            return {};
        }
        if (id >> 24 != epoch) {
            error = "frame " + std::to_string(id) + " belongs to an earlier stop";
            return {};
        }
        auto thread = thread_by_id(static_cast<uint32_t>((id >> 14) & 0x3ff));
        if (!thread.IsValid()) {
            error = "no such thread";
            return {};
        }
        const auto& frames = frames_of(thread);
        auto index = id & 0x3fff;
        if (index >= frames.size()) {
            error = "no such frame";
            return {};
        }
        auto frame = thread.GetFrameAtIndex(frames[index]);
        return std::pair{frame, *function_of(frame)};
    }
    FrameInfo describe(lldb::SBThread thread, size_t index) {
        FrameInfo info;
        const auto& frames = frames_of(thread);
        auto frame = thread.GetFrameAtIndex(frames[index]);
        auto function = *function_of(frame);
        info.thread = thread.GetIndexID() - 1;
        info.index = static_cast<uint32_t>(index);
        info.id = frame_id(info.thread, index);
        info.function = function;
        info.name = module().functions[function.value].name;
        auto line = frame.GetLineEntry();
        if (line.IsValid() && line.GetLine()) {
            info.line = line.GetLine();
            info.column = line.GetColumn();
            char path[4096];
            if (line.GetFileSpec().GetPath(path, sizeof path)) {
                auto file = find_source(compilation->sources, path);
                info.file = file ? compilation->sources.file(file).name : std::string(path);
                if (file) {
                    if (auto span = compilation->sources.locate(file, info.line,
                                                                std::max(info.column, 1u))) {
                        info.span = *span;
                    }
                }
            }
        }
        return info;
    }
    void settle() {
        ++epoch;
        yugo_frames.clear();
        memory.overlay.clear();
        stop.reset();
        auto current = process.GetState();
        if (current == lldb::eStateExited || current == lldb::eStateCrashed ||
            current == lldb::eStateDetached || !process.IsValid()) {
            finish();
            return;
        }
        state = SessionState::Stopped;
        auto thread = process.GetSelectedThread();
        for (uint32_t i = 0; i < process.GetNumThreads(); ++i) {
            auto candidate = process.GetThreadAtIndex(i);
            if (candidate.GetStopReason() != lldb::eStopReasonNone &&
                candidate.GetStopReason() != lldb::eStopReasonInvalid) {
                thread = candidate;
                break;
            }
        }
        StopInfo info;
        info.thread = thread.GetIndexID() - 1;
        info.epoch = epoch;
        switch (thread.GetStopReason()) {
        case lldb::eStopReasonBreakpoint: {
            auto id = static_cast<lldb::break_id_t>(thread.GetStopReasonDataAtIndex(0));
            if (id == debug_break) {
                info.reason = StopReason::DebugBreak;
            } else if (std::find(trap_breakpoints.begin(), trap_breakpoints.end(), id) !=
                       trap_breakpoints.end()) {
                info.reason = StopReason::Trap;
                info.text = trap_text(thread.GetFrameAtIndex(0));
                trap_message = info.text;
            } else {
                info.reason = StopReason::Breakpoint;
                for (size_t i = 0; i < native_breakpoints.size(); ++i) {
                    if (native_breakpoints[i].IsValid() && native_breakpoints[i].GetID() == id) {
                        info.breakpoints.push_back(static_cast<uint32_t>(i + 1));
                        ++breakpoints[i].hits;
                    }
                }
            }
            break;
        }
        case lldb::eStopReasonSignal:
        case lldb::eStopReasonException: {
            info.reason = StopReason::Trap;
            char description[512] = {};
            thread.GetStopDescription(description, sizeof description);
            info.text = description;
            trap_message = info.text;
            break;
        }
        case lldb::eStopReasonPlanComplete:
        case lldb::eStopReasonTrace:
            info.reason = StopReason::Step;
            break;
        default:
            info.reason = StopReason::Pause;
            break;
        }
        const auto& frames = frames_of(thread);
        if (!frames.empty()) {
            info.frame = describe(thread, 0);
            // Like the interpreter, `debug.breakpoint()` stops in its caller.
            if (info.reason == StopReason::DebugBreak && frames.size() > 1 &&
                info.frame.name == "debug.breakpoint") {
                info.frame = describe(thread, 1);
            }
        }
        stop = info;
    }
    std::string trap_text(lldb::SBFrame frame) {
        auto message = frame.FindVariable("message");
        auto size = frame.FindVariable("size");
        uint64_t address = message.IsValid() ? message.GetValueAsUnsigned(0) : 0;
        if (!address) {
            address = frame.FindRegister("x3").GetValueAsUnsigned(0);
        }
        uint64_t length = size.IsValid() ? size.GetValueAsUnsigned(0) : 0;
        std::string text;
        char c = 0;
        for (uint64_t i = 0; address && i < 4096 && (size.IsValid() ? i < length : true); ++i) {
            if (!memory.read(address + i, &c, 1) || (!size.IsValid() && !c)) {
                break;
            }
            text += c;
        }
        return text;
    }
    void finish() {
        state = SessionState::Exited;
        ExitInfo info;
        info.code = process.IsValid() ? process.GetExitStatus() : -1;
        if (info.code == 101) {
            info.error = trap_message.empty() ? "runtime error" : trap_message;
        }
        exit = info;
        stop.reset();
    }
    void surface(lldb::SBThread thread) {
        for (int i = 0; i < step_limit && process.GetState() == lldb::eStateStopped; ++i) {
            if (function_of(thread.GetFrameAtIndex(0))) {
                return;
            }
            bool yugo_caller = false;
            for (uint32_t f = 1; f < std::min<uint32_t>(thread.GetNumFrames(), 64); ++f) {
                yugo_caller = yugo_caller || function_of(thread.GetFrameAtIndex(f)).has_value();
            }
            if (!yugo_caller) {
                return;
            }
            thread.StepOut();
        }
    }
    std::optional<std::pair<std::vector<std::pair<std::string, lldb::SBValue>>, uint32_t>>
    variables(lldb::SBFrame frame) {
        std::vector<std::pair<std::string, lldb::SBValue>> result;
        auto list = frame.GetVariables(true, true, false, true);
        for (uint32_t i = 0; i < list.GetSize(); ++i) {
            auto value = list.GetValueAtIndex(i);
            auto name = value.GetName();
            if (name) {
                result.emplace_back(name, value);
            }
        }
        return std::pair{std::move(result), frame.GetLineEntry().GetLine()};
    }
    std::optional<uint64_t> address_of(lldb::SBValue value) {
        auto address = value.GetLoadAddress();
        if (address != LLDB_INVALID_ADDRESS) {
            return address;
        }
        auto data = value.GetData();
        lldb::SBError error;
        std::vector<uint8_t> bytes(data.GetByteSize());
        if (bytes.empty() ||
            data.ReadRawData(error, 0, bytes.data(), bytes.size()) != bytes.size()) {
            return {};
        }
        return memory.stash(bytes);
    }
    struct Resolved {
        mir::LocalId local;
        lldb::SBValue value;
        bool live = true;
    };
    std::vector<Resolved> resolve_locals(lldb::SBFrame frame, mir::FunctionId id) {
        std::vector<Resolved> result;
        const auto& function = module().functions[id.value];
        const auto& sources = compilation->sources;
        auto listed = variables(frame);
        FrameInfo position;
        auto line = frame.GetLineEntry();
        std::optional<SourceSpan> here;
        char path[4096];
        FileId file;
        if (line.IsValid() && line.GetFileSpec().GetPath(path, sizeof path)) {
            file = find_source(sources, path);
            if (file) {
                here = sources.locate(file, line.GetLine(), std::max(line.GetColumn(), 1u));
            }
        }
        std::unordered_map<std::string, size_t> shown;
        for (uint32_t i = 1; i < function.locals.size(); ++i) {
            const auto& local = function.locals[i];
            if (!visible(local)) {
                continue;
            }
            // Declarations not yet reached are in their DWARF block but hold garbage.
            if (here && local.span.file == here->file && local.span.begin > here->begin) {
                continue;
            }
            auto declared = sources.position(local.span).line;
            std::optional<lldb::SBValue> match;
            std::optional<lldb::SBValue> flag;
            for (auto& [name, value] : listed->first) {
                if (name == local.name &&
                    (!match || value.GetDeclaration().GetLine() == declared)) {
                    match = value;
                } else if (name == local.name + ".live") {
                    flag = value;
                }
            }
            if (!match) {
                continue;
            }
            Resolved resolved{{i}, *match, !flag || flag->GetValueAsUnsigned(1) != 0};
            if (auto found = shown.find(local.name); found != shown.end()) {
                result[found->second] = resolved;
            } else {
                shown[local.name] = result.size();
                result.push_back(resolved);
            }
        }
        return result;
    }
    enum class Step { In, Over, Out };
    bool step(uint32_t id, Step kind, std::string& error) {
        auto& impl = *this;
        if (impl.state != SessionState::Stopped) {
            error = "the program is not stopped";
            return false;
        }
        auto thread = impl.thread_by_id(id);
        if (!thread.IsValid()) {
            error = "no such thread";
            return false;
        }
        const auto& frames = impl.frames_of(thread);
        if (frames.empty()) {
            error = "the thread has no Yugo frames";
            return false;
        }
        thread.SetSelectedFrame(frames.front());
        for (uint32_t i = 0; i < frames.front(); ++i) {
            thread.StepOut();
        }
        lldb::SBError result;
        switch (kind) {
        case Step::In:
            thread.StepInto(nullptr, LLDB_INVALID_LINE_NUMBER, result, lldb::eOnlyDuringStepping);
            break;
        case Step::Over:
            thread.StepOver(lldb::eOnlyDuringStepping, result);
            break;
        case Step::Out:
            thread.StepOut(result);
            break;
        }
        if (result.Fail()) {
            error = result.GetCString() ? result.GetCString() : "step failed";
            return false;
        }
        impl.surface(thread);
        impl.settle();
        return true;
    }
    bool launch(std::string& error) {
        auto& impl = *this;
        impl.kill();
        std::vector<const char*> argv;
        for (const auto& argument : impl.options.arguments) {
            argv.push_back(argument.c_str());
        }
        argv.push_back(nullptr);
        lldb::SBLaunchInfo info(argv.data());
        info.SetWorkingDirectory(impl.options.directory.c_str());
        info.AddOpenFileAction(0, "/dev/null", true, false);
        info.AddOpenFileAction(1, impl.output_path.c_str(), false, true);
        info.AddOpenFileAction(2, impl.error_path.c_str(), false, true);
        lldb::SBError launch;
        impl.trap_message.clear();
        impl.exit.reset();
        impl.memory.process = impl.process = impl.target.Launch(info, launch);
        if (launch.Fail() || !impl.process.IsValid()) {
            error = std::string("the process could not be launched: ") +
                    (launch.GetCString() ? launch.GetCString() : "unknown error");
            impl.state = SessionState::Idle;
            return false;
        }
        impl.settle();
        return true;
    }
    std::unique_ptr<ValueSource> source_of(const Resolved& resolved, mir::FunctionId id) {
        auto type = module().functions[id.value].locals[resolved.local.value].type;
        auto address = address_of(resolved.value);
        if (!resolved.live || !address) {
            return {};
        }
        return native_value(module(), *layouts, memory, type, *address);
    }
};

NativeDebugger::NativeDebugger() : impl_(std::make_unique<Impl>()) {}
NativeDebugger::~NativeDebugger() = default;

bool NativeDebugger::load(NativeLaunchOptions options, std::string& error) {
    auto& impl = *impl_;
    impl.kill();
    impl.options = std::move(options);
    impl.compilation = compile(impl.options.inputs, impl.options.compile);
    if (!impl.compilation->ok()) {
        error = "compilation failed";
        return false;
    }
    std::error_code ignored;
    std::filesystem::create_directories(impl.options.directory, ignored);
    auto build = impl.options.build;
    build.output = impl.options.directory / "program";
    build.backend.debug_info = DebugInfoLevel::Full;
    build.backend.optimization = impl.options.optimization;
    build.keep_object = true; // The debug map points at the object in this directory.
    auto built = build_executable(*impl.compilation, build);
    if (!built.success) {
        error = "build failed";
        return false;
    }
    impl.executable = built.executable;
    impl.layouts.emplace(impl.module().types, impl.module().target);
    impl.functions.clear();
    for (uint32_t i = 1; i < impl.module().functions.size(); ++i) {
        const auto& function = impl.module().functions[i];
        if (!function.symbol.empty() && !function.artificial && !function.external) {
            impl.functions.emplace(function.symbol, mir::FunctionId{i});
        }
    }
    initialize_lldb();
    if (!impl.debugger.IsValid()) {
        impl.debugger = lldb::SBDebugger::Create(false);
        impl.debugger.SetAsync(false);
        impl.debugger.SkipLLDBInitFiles(true);
    }
    impl.target = impl.debugger.CreateTarget(impl.executable.c_str());
    if (!impl.target.IsValid()) {
        error = "the debugger could not load " + impl.executable.string();
        return false;
    }
    impl.memory.target = impl.target;
    impl.trap_breakpoints.clear();
    if (impl.options.stop_on_trap) {
        for (auto symbol : trap_symbols) {
            impl.trap_breakpoints.push_back(impl.target.BreakpointCreateByName(symbol).GetID());
        }
    }
    impl.debug_break = impl.target.BreakpointCreateByName(debug_break_symbol).GetID();
    impl.breakpoints.clear();
    impl.native_breakpoints.clear();
    impl.state = SessionState::Idle;
    impl.stop.reset();
    impl.exit.reset();
    impl.trap_message.clear();
    impl.output_path = impl.options.directory / "stdout.txt";
    impl.error_path = impl.options.directory / "stderr.txt";
    return true;
}
Compilation* NativeDebugger::compilation() {
    return impl_->compilation.get();
}
std::vector<Breakpoint>
NativeDebugger::set_breakpoints(const std::string& file,
                                const std::vector<SourceBreakpoint>& requested) {
    auto& impl = *impl_;
    std::vector<Breakpoint> result;
    if (!impl.target.IsValid()) {
        return result;
    }
    auto id = find_source(impl.compilation->sources, file);
    for (size_t i = 0; i < impl.breakpoints.size(); ++i) {
        if (!impl.breakpoints[i].function && impl.breakpoints[i].file == id &&
            impl.native_breakpoints[i].IsValid()) {
            impl.target.BreakpointDelete(impl.native_breakpoints[i].GetID());
            impl.native_breakpoints[i] = {};
            impl.breakpoints[i].verified = false;
        }
    }
    for (const auto& request : requested) {
        Breakpoint breakpoint;
        breakpoint.id = static_cast<uint32_t>(impl.breakpoints.size() + 1);
        breakpoint.file = id;
        breakpoint.requested_line = request.line;
        lldb::SBBreakpoint native;
        if (!id) {
            breakpoint.message = "no source file named '" + file + "'";
        } else {
            auto name = impl.compilation->sources.file(id).name;
            native = impl.target.BreakpointCreateByLocation(name.c_str(), request.line);
            if (native.IsValid() && !request.condition.empty()) {
                breakpoint.message = "native breakpoints ignore conditions";
            }
            if (native.IsValid() && native.GetNumLocations()) {
                breakpoint.verified = true;
                auto entry = native.GetLocationAtIndex(0).GetAddress().GetLineEntry();
                breakpoint.line = entry.IsValid() ? entry.GetLine() : request.line;
            } else {
                breakpoint.message = "no code at this line";
                if (native.IsValid()) {
                    impl.target.BreakpointDelete(native.GetID());
                }
                native = {};
            }
        }
        impl.breakpoints.push_back(breakpoint);
        impl.native_breakpoints.push_back(native);
        result.push_back(breakpoint);
    }
    return result;
}
std::vector<Breakpoint>
NativeDebugger::set_function_breakpoints(const std::vector<std::string>& names) {
    auto& impl = *impl_;
    std::vector<Breakpoint> result;
    if (!impl.target.IsValid()) {
        return result;
    }
    for (size_t i = 0; i < impl.breakpoints.size(); ++i) {
        if (impl.breakpoints[i].function && impl.native_breakpoints[i].IsValid()) {
            impl.target.BreakpointDelete(impl.native_breakpoints[i].GetID());
            impl.native_breakpoints[i] = {};
            impl.breakpoints[i].verified = false;
        }
    }
    for (const auto& name : names) {
        Breakpoint breakpoint;
        breakpoint.id = static_cast<uint32_t>(impl.breakpoints.size() + 1);
        breakpoint.function = true;
        lldb::SBBreakpoint native;
        for (const auto& [symbol, function] : impl.functions) {
            if (impl.module().functions[function.value].name == name) {
                native = impl.target.BreakpointCreateByName(symbol.c_str());
                breakpoint.verified = native.IsValid() && native.GetNumLocations();
                breakpoint.line =
                    impl.compilation->sources.position(impl.module().functions[function.value].span)
                        .line;
                break;
            }
        }
        if (!breakpoint.verified) {
            breakpoint.message = "no function named '" + name + "'";
        }
        impl.breakpoints.push_back(breakpoint);
        impl.native_breakpoints.push_back(native);
        result.push_back(breakpoint);
    }
    return result;
}
bool NativeDebugger::run(std::string& error) {
    auto& impl = *impl_;
    if (!impl.target.IsValid()) {
        error = "no program is loaded";
        return false;
    }
    return impl.launch(error);
}
bool NativeDebugger::resume(std::string& error) {
    auto& impl = *impl_;
    if (impl.state != SessionState::Stopped) {
        error = "the program is not stopped";
        return false;
    }
    auto result = impl.process.Continue();
    if (result.Fail()) {
        error = result.GetCString() ? result.GetCString() : "continue failed";
        return false;
    }
    impl.settle();
    return true;
}
bool NativeDebugger::step_in(uint32_t thread, std::string& error) {
    return impl_->step(thread, Impl::Step::In, error);
}
bool NativeDebugger::step_over(uint32_t thread, std::string& error) {
    return impl_->step(thread, Impl::Step::Over, error);
}
bool NativeDebugger::step_out(uint32_t thread, std::string& error) {
    return impl_->step(thread, Impl::Step::Out, error);
}
void NativeDebugger::terminate() {
    impl_->kill();
    if (impl_->state != SessionState::Idle) {
        impl_->state = SessionState::Exited;
    }
}
SessionState NativeDebugger::state() const {
    return impl_->state;
}
std::optional<StopInfo> NativeDebugger::last_stop() const {
    return impl_->stop;
}
std::optional<ExitInfo> NativeDebugger::exit_info() const {
    return impl_->exit;
}
std::string NativeDebugger::output() const {
    return impl_->output_path.empty() ? std::string() : read_file(impl_->output_path);
}
std::optional<std::vector<ThreadInfo>> NativeDebugger::threads(std::string& error) {
    auto& impl = *impl_;
    if (impl.state != SessionState::Stopped) {
        error = "the program is not stopped";
        return {};
    }
    std::vector<ThreadInfo> result;
    for (uint32_t i = 0; i < impl.process.GetNumThreads(); ++i) {
        auto thread = impl.process.GetThreadAtIndex(i);
        const auto& frames = impl.frames_of(thread);
        if (frames.empty()) {
            continue;
        }
        auto name = thread.GetName();
        auto id = thread.GetIndexID() - 1;
        result.push_back(
            {id, name ? name : (id ? "thread " + std::to_string(id) : "main"), frames.size()});
    }
    return result;
}
std::optional<std::vector<FrameInfo>> NativeDebugger::stack(uint32_t id, size_t start, size_t count,
                                                            std::string& error) {
    auto& impl = *impl_;
    if (impl.state != SessionState::Stopped) {
        error = "the program is not stopped";
        return {};
    }
    auto thread = impl.thread_by_id(id);
    if (!thread.IsValid()) {
        error = "no such thread";
        return {};
    }
    std::vector<FrameInfo> result;
    auto total = impl.frames_of(thread).size();
    for (size_t i = start; i < total && result.size() < count && i < 0x3fff; ++i) {
        result.push_back(impl.describe(thread, i));
    }
    return result;
}
std::optional<std::vector<RenderedValue>> NativeDebugger::locals(uint64_t id, unsigned depth,
                                                                 std::string& error) {
    auto& impl = *impl_;
    auto decoded = impl.decode(id, error);
    if (!decoded) {
        return {};
    }
    auto [frame, function] = *decoded;
    std::vector<RenderedValue> result;
    const auto& body = impl.module().functions[function.value];
    for (const auto& resolved : impl.resolve_locals(frame, function)) {
        const auto& local = body.locals[resolved.local.value];
        auto source = impl.source_of(resolved, function);
        if (!source) {
            source = unavailable(local.type, "not live");
        }
        result.push_back(render(impl.module(), *source, local.name, local.name, depth, limits));
    }
    return result;
}
std::optional<RenderedValue> NativeDebugger::evaluate(uint64_t id, std::string_view expression,
                                                      unsigned depth, std::string& error) {
    auto& impl = *impl_;
    auto decoded = impl.decode(id, error);
    if (!decoded) {
        return {};
    }
    auto path = parse_path(expression, error);
    if (!path) {
        return {};
    }
    auto [frame, function] = *decoded;
    for (const auto& resolved : impl.resolve_locals(frame, function)) {
        if (impl.module().functions[function.value].locals[resolved.local.value].name !=
            path->root) {
            continue;
        }
        auto source = impl.source_of(resolved, function);
        if (!source) {
            error = "'" + path->root + "' is not live";
            return {};
        }
        auto value = resolve(impl.module(), std::move(source), path->steps, error);
        if (!value) {
            return {};
        }
        return render(impl.module(), *value, path_text(*path), path_text(*path), depth, limits);
    }
    error = "no variable named '" + path->root + "' in this frame";
    return {};
}
}
