#include "yugo/rpc.h"

#include <cerrno>
#include <charconv>
#include <optional>
#include <unistd.h>

namespace yugo::rpc {
namespace {
bool equal_ignoring_case(std::string_view a, std::string_view b) {
    if (a.size() != b.size()) {
        return false;
    }
    for (size_t i = 0; i < a.size(); ++i) {
        auto lower = [](char c) { return c >= 'A' && c <= 'Z' ? static_cast<char>(c + 32) : c; };
        if (lower(a[i]) != lower(b[i])) {
            return false;
        }
    }
    return true;
}
}

void Framer::append(std::string_view bytes) {
    if (malformed_) {
        return;
    }
    // Compact lazily so a stream of small messages stays linear.
    if (consumed_ && consumed_ >= buffer_.size() / 2) {
        buffer_.erase(0, consumed_);
        consumed_ = 0;
    }
    buffer_.append(bytes);
}
FrameStatus Framer::fail(std::string message) {
    malformed_ = true;
    error_ = std::move(message);
    buffer_.clear();
    consumed_ = 0;
    return FrameStatus::Malformed;
}
FrameStatus Framer::next(std::string& body) {
    if (malformed_) {
        return FrameStatus::Malformed;
    }
    std::string_view pending(buffer_.data() + consumed_, buffer_.size() - consumed_);
    auto header_end = pending.find("\r\n\r\n");
    if (header_end == std::string_view::npos) {
        if (pending.size() > limits_.header) {
            return fail("header block exceeds " + std::to_string(limits_.header) + " bytes");
        }
        return FrameStatus::NeedMore;
    }
    if (header_end > limits_.header) {
        return fail("header block exceeds " + std::to_string(limits_.header) + " bytes");
    }
    std::optional<size_t> length;
    auto headers = pending.substr(0, header_end);
    for (size_t start = 0; start <= headers.size();) {
        auto end = headers.find("\r\n", start);
        auto line =
            headers.substr(start, end == std::string_view::npos ? headers.npos : end - start);
        auto colon = line.find(':');
        if (colon != std::string_view::npos &&
            equal_ignoring_case(line.substr(0, colon), "Content-Length")) {
            auto value = line.substr(colon + 1);
            while (!value.empty() && (value.front() == ' ' || value.front() == '\t')) {
                value.remove_prefix(1);
            }
            while (!value.empty() && (value.back() == ' ' || value.back() == '\t')) {
                value.remove_suffix(1);
            }
            size_t parsed = 0;
            auto result = std::from_chars(value.data(), value.data() + value.size(), parsed);
            if (value.empty() || result.ec != std::errc{} ||
                result.ptr != value.data() + value.size()) {
                return fail("invalid Content-Length");
            }
            length = parsed;
        }
        if (end == std::string_view::npos) {
            break;
        }
        start = end + 2;
    }
    if (!length) {
        return fail("missing Content-Length");
    }
    if (*length > limits_.content) {
        return fail("message of " + std::to_string(*length) + " bytes exceeds " +
                    std::to_string(limits_.content) + " bytes");
    }
    if (pending.size() - header_end - 4 < *length) {
        return FrameStatus::NeedMore;
    }
    body.assign(pending.substr(header_end + 4, *length));
    consumed_ += header_end + 4 + *length;
    return FrameStatus::Frame;
}
std::string frame(std::string_view body) {
    std::string result = "Content-Length: " + std::to_string(body.size()) + "\r\n\r\n";
    result.append(body);
    return result;
}
bool read_stream(int fd, const std::function<bool(std::string_view)>& consume) {
    char buffer[65536];
    while (true) {
        ssize_t count = ::read(fd, buffer, sizeof buffer);
        if (count > 0) {
            if (!consume(std::string_view(buffer, static_cast<size_t>(count)))) {
                return true;
            }
        } else if (count == 0) {
            return true;
        } else if (errno != EINTR) {
            return false;
        }
    }
}
}
