#ifndef YUGO_INTEGER_LITERAL_H
#define YUGO_INTEGER_LITERAL_H

#include <cstddef>
#include <string_view>

namespace yugo::detail {
struct IntegerRadix {
    unsigned base = 10;
    size_t prefix = 0;
};

// Inspect spelling only: native and logical integers have different magnitude limits.
inline IntegerRadix integer_radix(std::string_view text) {
    if (text.size() >= 2 && text[0] == '0') {
        switch (text[1]) {
        case 'x':
        case 'X':
            return {16, 2};
        case 'o':
        case 'O':
            return {8, 2};
        case 'b':
        case 'B':
            return {2, 2};
        }
    }
    return {};
}

inline unsigned integer_digit(char c) {
    if (c >= '0' && c <= '9') {
        return c - '0';
    }
    if (c >= 'a' && c <= 'f') {
        return c - 'a' + 10;
    }
    if (c >= 'A' && c <= 'F') {
        return c - 'A' + 10;
    }
    return 16;
}
}

#endif
