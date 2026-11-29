#ifndef YUGO_BUILD_PROGRESS_H
#define YUGO_BUILD_PROGRESS_H
#include "build/execute_internal.h"
#include <chrono>
#include <optional>
#include <utility>
#include <vector>

namespace yugo {
enum class ProgressMode { Auto, Plain, Off };

class BuildProgress final : public build::ExecutionProgress {
  public:
    BuildProgress(std::ostream& err, ProgressMode mode, bool cli, bool plain_only);
    ~BuildProgress();

    bool enabled() const {
        return enabled_;
    }
    bool interactive() const override {
        return interactive_;
    }
    void begin(size_t total) override;
    void update(size_t completed, std::string_view action, size_t running) override;
    void completed(size_t count, std::string_view action) override;
    void console_started() override;
    void console_finished() override;
    void clear() override;
    void note_output(bool errors, std::string_view bytes, bool streamed) override;

    void phase(std::string_view verb, std::string_view name);
    void mark_up_to_date() {
        up_to_date_ = true;
    }
    void finish();

  private:
    using Clock = std::chrono::steady_clock;
    struct Activity {
        size_t completed = 0;
        std::string_view action;
        size_t running = 0;
        bool operator==(const Activity&) const = default;
    };

    void draw(std::string line, size_t width);
    void line(std::string_view text);
    void start_line();
    void write_completion(size_t count, std::string_view action);

    std::ostream& err_;
    bool enabled_ = false, interactive_ = false, shares_stdout_ = false;
    bool visible_ = false, needs_newline_ = false, streaming_ = false, up_to_date_ = false;
    size_t console_depth_ = 0;
    std::optional<size_t> total_;
    Activity displayed_;
    // Action names are borrowed from the graph until the last console action exits.
    std::vector<std::pair<size_t, std::string_view>> pending_;
    Clock::time_point started_, next_draw_;
};
} // namespace yugo
#endif
