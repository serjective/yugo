#include "sexpr.h"
#include <stdexcept>

namespace yugo::proof::sexpr {
namespace {
class Reader {
  public:
    explicit Reader(std::string_view text) : text_(text) {}
    std::vector<Node> all() {
        std::vector<Node> result;
        skip();
        while (at_ < text_.size()) {
            result.push_back(read(0));
            skip();
        }
        return result;
    }

  private:
    std::string_view text_;
    size_t at_ = 0, nodes_ = 0;

    void skip() {
        while (at_ < text_.size()) {
            if (text_[at_] == ';') {
                while (at_ < text_.size() && text_[at_] != '\n') {
                    ++at_;
                }
            } else if (text_[at_] == ' ' || text_[at_] == '\n' || text_[at_] == '\t' ||
                       text_[at_] == '\r') {
                ++at_;
            } else {
                return;
            }
        }
    }
    Node read(unsigned depth) {
        if (depth > 512 || ++nodes_ > 4'000'000) {
            throw std::length_error("solver output exceeds the reader limits");
        }
        skip();
        if (at_ >= text_.size()) {
            throw std::invalid_argument("truncated solver output");
        }
        Node node;
        if (text_[at_] == '(') {
            ++at_;
            node.list = true;
            skip();
            while (at_ < text_.size() && text_[at_] != ')') {
                node.items.push_back(read(depth + 1));
                skip();
            }
            if (at_ >= text_.size()) {
                throw std::invalid_argument("unbalanced solver output");
            }
            ++at_;
            return node;
        }
        if (text_[at_] == ')') {
            throw std::invalid_argument("unbalanced solver output");
        }
        if (text_[at_] == '|') {
            auto end = text_.find('|', at_ + 1);
            if (end == std::string_view::npos) {
                throw std::invalid_argument("unterminated quoted symbol in solver output");
            }
            node.atom = std::string(text_.substr(at_ + 1, end - at_ - 1));
            at_ = end + 1;
            return node;
        }
        auto begin = at_;
        while (at_ < text_.size() && text_[at_] != '(' && text_[at_] != ')' && text_[at_] != ' ' &&
               text_[at_] != '\n' && text_[at_] != '\t' && text_[at_] != '\r' &&
               text_[at_] != ';') {
            ++at_;
        }
        node.atom = std::string(text_.substr(begin, at_ - begin));
        return node;
    }
};
}
std::vector<Node> read(std::string_view text) {
    return Reader(text).all();
}
}
