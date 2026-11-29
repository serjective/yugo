#ifndef YUGO_NATIVE_DEBUGGER_H
#define YUGO_NATIVE_DEBUGGER_H
#include "yugo/debug.h"
#include "yugo/driver.h"
#include <filesystem>

namespace yugo::debug {
struct NativeLaunchOptions {
    std::vector<SourceInput> inputs;
    CompileOptions compile;
    std::filesystem::path directory;
    BuildOptions build; // output, backend.debug_info and optimization are overridden
    unsigned optimization = 0;
    std::vector<std::string> arguments;
    bool stop_on_trap = true;
};
// A synchronous native session: every resumption returns after the next stop or
// the exit. Public methods must be called from one thread.
class NativeDebugger {
  public:
    NativeDebugger();
    ~NativeDebugger();
    NativeDebugger(const NativeDebugger&) = delete;
    NativeDebugger& operator=(const NativeDebugger&) = delete;

    bool load(NativeLaunchOptions options, std::string& error);
    Compilation* compilation();
    std::vector<Breakpoint> set_breakpoints(const std::string& file,
                                            const std::vector<SourceBreakpoint>& breakpoints);
    std::vector<Breakpoint> set_function_breakpoints(const std::vector<std::string>& names);
    bool run(std::string& error);
    bool resume(std::string& error);
    bool step_in(uint32_t thread, std::string& error);
    bool step_over(uint32_t thread, std::string& error);
    bool step_out(uint32_t thread, std::string& error);
    void terminate();

    SessionState state() const;
    std::optional<StopInfo> last_stop() const;
    std::optional<ExitInfo> exit_info() const;
    std::string output() const;
    std::optional<std::vector<ThreadInfo>> threads(std::string& error);
    std::optional<std::vector<FrameInfo>> stack(uint32_t thread, size_t start, size_t count,
                                                std::string& error);
    std::optional<std::vector<RenderedValue>> locals(uint64_t frame, unsigned depth,
                                                     std::string& error);
    std::optional<RenderedValue> evaluate(uint64_t frame, std::string_view expression,
                                          unsigned depth, std::string& error);
    RenderLimits limits;

  private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};
}
#endif
