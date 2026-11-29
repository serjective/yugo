#ifndef YUGO_BUILD_EXECUTE_INTERNAL_H
#define YUGO_BUILD_EXECUTE_INTERNAL_H
#include "yugo/build/graph.h"

namespace yugo::build {
// The executor serializes notifications and tool output with the same lock.
class ExecutionProgress {
  public:
    virtual bool interactive() const = 0;
    virtual void begin(size_t total) = 0;
    virtual void update(size_t completed, std::string_view action, size_t running) = 0;
    virtual void completed(size_t count, std::string_view action) = 0;
    virtual void console_started() = 0;
    virtual void console_finished() = 0;
    virtual void clear() = 0;
    virtual void note_output(bool errors, std::string_view bytes, bool streamed = false) = 0;

  protected:
    ~ExecutionProgress() = default;
};

ExecutionResult execute_with_progress(const Graph& graph, const Context& context,
                                      const ExecutionOptions& options, Diagnostics& diagnostics,
                                      std::ostream& out, std::ostream& err,
                                      ExecutionProgress* progress);
} // namespace yugo::build
#endif
