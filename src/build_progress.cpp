#include "build_progress.h"
#include "yugo/support.h"
#include <iomanip>
#include <locale>
#include <ostream>
#include <sstream>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <unistd.h>

namespace yugo {
namespace {
std::string count_label(size_t completed, size_t total) {
    return "[" + std::to_string(completed) + "/" + std::to_string(total) + "]";
}

size_t terminal_width() {
    winsize size{};
    if (ioctl(STDERR_FILENO, TIOCGWINSZ, &size) == 0 && size.ws_col != 0) {
        return size.ws_col - 1; // Keep the last column free for terminals that wrap there.
    }
    return 79;
}

bool shared_output() {
    struct stat out{}, err{};
    return fstat(STDOUT_FILENO, &out) == 0 && fstat(STDERR_FILENO, &err) == 0 &&
           out.st_dev == err.st_dev && out.st_ino == err.st_ino;
}
} // namespace

BuildProgress::BuildProgress(std::ostream& err, ProgressMode mode, bool cli, bool plain_only)
    : err_(err) {
    enabled_ = mode == ProgressMode::Plain || (mode == ProgressMode::Auto && cli);
    if (!enabled_) {
        return;
    }
    started_ = Clock::now();
    shares_stdout_ = cli && shared_output();
    if (mode == ProgressMode::Auto && !plain_only && isatty(STDERR_FILENO)) {
        auto term = process_environment("TERM").value_or("");
        auto ci = process_environment("CI").value_or("");
        interactive_ =
            !term.empty() && term != "dumb" && (ci.empty() || ci == "0" || ci == "false");
    }
}

BuildProgress::~BuildProgress() {
    clear();
}

void BuildProgress::begin(size_t total) {
    total_ = total;
    if (!interactive_ && total != 0) {
        line(count_label(0, total) + " Building");
    }
}

void BuildProgress::update(size_t completed, std::string_view action, size_t running) {
    if (!running || streaming_) {
        return;
    }
    Activity activity{completed, action, running};
    if (visible_ && displayed_ == activity) {
        return;
    }
    auto now = Clock::now();
    if (now < next_draw_) {
        return;
    }
    auto width = terminal_width();
    auto count = count_label(completed, *total_);
    std::string label;
    constexpr size_t bar_width = 12;
    if (width >= count.size() + bar_width + 25) {
        // At least one selected action is still running, so filled is less than bar_width.
        size_t filled = completed * bar_width / *total_;
        label =
            "[" + std::string(filled, '=') + ">" + std::string(bar_width - filled - 1, ' ') + "] ";
    }
    label += count;
    label += "  Building ";
    label += action;
    if (running > 1) {
        label += " (+" + std::to_string(running - 1) + " running)";
    }
    draw(std::move(label), width);
    displayed_ = activity;
    next_draw_ = now + std::chrono::milliseconds(100);
}

void BuildProgress::completed(size_t count, std::string_view action) {
    if (interactive_) {
        return;
    }
    if (console_depth_) {
        pending_.push_back({count, action});
    } else {
        write_completion(count, action);
    }
}

void BuildProgress::console_started() {
    ++console_depth_;
}

void BuildProgress::console_finished() {
    if (--console_depth_ == 0) {
        streaming_ = false;
        for (const auto& [count, action] : pending_) {
            write_completion(count, action);
        }
        pending_.clear();
    }
}

void BuildProgress::phase(std::string_view verb, std::string_view name) {
    auto label = std::string(verb) + " " + std::string(name);
    if (interactive_) {
        draw(std::move(label), terminal_width());
    } else {
        line(label);
    }
}

void BuildProgress::finish() {
    std::ostringstream summary;
    summary.imbue(std::locale::classic());
    if (total_) {
        summary << count_label(*total_, *total_) << ' ';
    }
    auto seconds = std::chrono::duration<double>(Clock::now() - started_).count();
    summary << (up_to_date_ ? "Up to date in " : "Finished in ") << std::fixed
            << std::setprecision(2) << seconds << 's';
    line(summary.str());
}

void BuildProgress::clear() {
    if (visible_) {
        err_ << "\r\x1b[2K" << std::flush;
        visible_ = false;
    }
}

void BuildProgress::note_output(bool errors, std::string_view bytes, bool streamed) {
    streaming_ |= streamed;
    if ((errors || shares_stdout_) && !bytes.empty()) {
        needs_newline_ = bytes.back() != '\n';
    }
}

void BuildProgress::start_line() {
    clear();
    if (needs_newline_) {
        err_ << '\n';
        needs_newline_ = false;
    }
}

void BuildProgress::draw(std::string text, size_t width) {
    if (text.size() > width) {
        text.resize(width);
        if (width >= 3) {
            text.replace(width - 3, 3, "...");
        }
    }
    start_line();
    err_ << text << std::flush;
    visible_ = !text.empty();
}

void BuildProgress::line(std::string_view text) {
    start_line();
    err_ << text << '\n' << std::flush;
}

void BuildProgress::write_completion(size_t count, std::string_view action) {
    line(count_label(count, *total_) + " Built " + std::string(action));
}
} // namespace yugo
