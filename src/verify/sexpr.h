#ifndef YUGO_VERIFY_SEXPR_H
#define YUGO_VERIFY_SEXPR_H
#include <string>
#include <string_view>
#include <vector>

namespace yugo::proof::sexpr {
// An atom or a list. A `|quoted|` symbol is an atom without its bars.
struct Node {
    std::string atom;
    std::vector<Node> items;
    bool list = false;
};
std::vector<Node> read(std::string_view text);
}
#endif
