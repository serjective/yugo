#ifndef YUGO_MIR_STATICS_H
#define YUGO_MIR_STATICS_H
#include "yugo/interpreter.h"
#include <functional>
#include <memory>

namespace yugo::mir {
enum class StaticStop : uint8_t {
    SideEffect,
    State,
    Trap,
    Value,
    Limit,
    Effect,
    Internal,
};
struct StaticOutcome {
    bool folded = false;
    StaticData data;
    StaticStop stop = StaticStop::Internal;
    std::string reason;
    SourceSpan span;
    std::vector<TraceFrame> backtrace;
};
class StaticEvaluator {
  public:
    explicit StaticEvaluator(const Module& module);
    ~StaticEvaluator();
    StaticOutcome evaluate(GlobalId global, FunctionId initializer, BlockId start, BlockId stop,
                           uint64_t steps);
    void skip(GlobalId global);
    void begin_module();
    uint64_t module_steps() const;
    uint64_t steps_used() const;
    std::vector<std::string>& strings();

  private:
    struct Engine;
    std::unique_ptr<Engine> engine_;
};
void on_interpreter_stack(const std::function<void()>& body);
}
#endif
