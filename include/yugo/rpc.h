#ifndef YUGO_RPC_H
#define YUGO_RPC_H
#include <cstddef>
#include <functional>
#include <string>
#include <string_view>

namespace yugo::rpc {
struct FramerLimits {
    size_t header = 4096;
    size_t content = size_t{16} << 20;
};
enum class FrameStatus { Frame, NeedMore, Malformed };
// Incremental decoder. A malformed header block (missing or invalid Content-Length,
// headers or body over the limits) is sticky: the stream cannot be resynchronized.
class Framer {
  public:
    explicit Framer(FramerLimits limits = {}) : limits_(limits) {}
    void append(std::string_view bytes);
    FrameStatus next(std::string& body);
    const std::string& error() const {
        return error_;
    }
    size_t buffered() const {
        return buffer_.size() - consumed_;
    }

  private:
    FrameStatus fail(std::string message);
    FramerLimits limits_;
    std::string buffer_;
    size_t consumed_ = 0;
    bool malformed_ = false;
    std::string error_;
};
std::string frame(std::string_view body);
bool read_stream(int fd, const std::function<bool(std::string_view)>& consume);
}
#endif
