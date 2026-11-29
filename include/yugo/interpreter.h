#ifndef YUGO_INTERPRETER_H
#define YUGO_INTERPRETER_H
#include "yugo/mir.h"
#include "yugo/system_host.h"
#include "yugo/value_source.h"
#include <memory>

namespace yugo::mir {
struct TraceFrame {
    FunctionId function;
    SourceSpan span;
};
struct Interpretation {
    uint64_t result = 0;
    std::string output, error;
    std::string code;
    bool exited = false;
    bool resource_limit = false;
    SourceSpan trap_span;
    // Innermost first (at most 64 frames) for a trap on any interpreter thread.
    std::vector<TraceFrame> backtrace;
    // The trapping thread's most recent statements, oldest first (the flight
    // recorder; empty unless InterpretOptions::history is set).
    std::vector<TraceFrame> history;
    uint64_t steps = 0;
    // Owners still holding strong references when the entry function returned
    // (ARC cycles and deliberate leaks; globals keep theirs for the process).
    struct LiveOwner {
        std::string type;
        std::vector<TraceFrame> allocated; // Allocation stack, innermost first (<= 4).
        uint64_t strong = 0;
    };
    std::vector<LiveOwner> live_owners; // At most 16 samples.
    uint64_t live_owner_count = 0;
    bool ok() const {
        return error.empty();
    }
};
struct FrameView {
    FunctionId function;
    SourceSpan span;
    uint32_t block = 0;
    ScopeId scope;
    uint32_t statement = 0;
    uint32_t instruction = 0; // Index in the block (its size for the terminator).
    bool terminator = false;
    bool coroutine = false; // An async frame resumed by a poll.
    // A return point: a function this instruction called has returned. It shares its time
    // with the next step, so it is never a time to return to.
    bool returned = false;
};
struct LocalEnd {
    SourceSpan span;
    bool dropped = false;
};
// Read-only access to a stopped interpretation, valid only during an observer
// callback on the interpreter thread that invoked it.
class Execution {
  public:
    virtual ~Execution() = default;
    virtual uint32_t thread() const = 0;
    virtual std::vector<uint32_t> threads() const = 0;
    virtual size_t frame_count(uint32_t thread) const = 0;
    // Frame zero is the innermost.
    virtual FrameView frame(uint32_t thread, size_t index) const = 0;
    virtual bool live(uint32_t thread, size_t frame, LocalId local) const = 0;
    virtual std::vector<TraceFrame> history(uint32_t thread) const = 0;
    virtual std::optional<LocalEnd> ended(uint32_t thread, size_t frame, LocalId local) const = 0;
    virtual std::unique_ptr<debug::ValueSource> local(uint32_t thread, size_t frame,
                                                      LocalId local) = 0;
    virtual std::unique_ptr<debug::ValueSource> global(GlobalId global) = 0;
    virtual uint64_t time() const = 0;
    [[noreturn]] virtual void abort(std::string message) = 0;
};
// Receives execution events. Callbacks run on the interpreter thread that holds
// the scheduler baton, so blocking inside one stops every interpreter thread.
class ExecutionObserver {
  public:
    virtual ~ExecutionObserver() = default;
    // Before every instruction and terminator, and again at an instruction after a function
    // it called returns (a return point; the frame is still at that instruction).
    virtual void step(Execution& execution) = 0;
    virtual void debug_break(Execution&) {}
    virtual void mark(Execution&, std::string_view) {}
    // A trap is about to unwind; the shadow stack is still intact.
    virtual void trap(Execution&, std::string_view) {}
    virtual void output(std::string_view) {}
};
struct InterpretOptions {
    FunctionId entry;
    uint64_t steps = 1000000;
    ExecutionObserver* observer = nullptr;
    // Deterministic collection hash seeds; none uses host entropy.
    std::optional<uint64_t> seed;
    uint32_t history = 0;
    // Executes `_yugo_sys_*` calls; none traps on every foreign call (the oracle).
    SystemHost* system = nullptr;
    bool verified = false;
    // Runs every kernel's groups as interpreter threads. Normally only kernels whose code
    // synchronizes (barriers, subgroup operations) do; tests force it to cover both paths.
    bool threaded_gpu = false;
};
Interpretation interpret(const Module& module, const InterpretOptions& options);
Interpretation interpret(const Module& module, FunctionId entry = {}, uint64_t steps = 1000000);
}
#endif
