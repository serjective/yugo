#include "platform.h"
// Round the exact decimal expansion once to avoid double rounding. Storage and
// work are bounded independently of the host floating environment.
namespace yugo::rt {
unsigned format_f64(double value, char* output) {
    uint64_t bits;
    __builtin_memcpy(&bits, &value, sizeof(bits));
    unsigned written = 0;
    unsigned exponent = static_cast<unsigned>((bits >> 52) & 2047);
    uint64_t mantissa = bits & ((uint64_t(1) << 52) - 1);
    // Preserve Yugo's original Darwin spelling: NaN signs/payloads are not text.
    if ((bits >> 63) && !(exponent == 2047 && mantissa)) {
        output[written++] = '-';
    }
    if (exponent == 2047) {
        const char* word = mantissa ? "nan" : "inf";
        for (unsigned i = 0; i < 3; ++i) {
            output[written++] = word[i];
        }
        return written;
    }
    if (!exponent && !mantissa) {
        output[written++] = '0';
        return written;
    }
    int power = exponent ? static_cast<int>(exponent) - 1023 - 52 : -1074;
    if (exponent) {
        mantissa |= uint64_t(1) << 52;
    }
    uint32_t limbs[128]{};
    unsigned used = 0;
    do {
        limbs[used++] = static_cast<uint32_t>(mantissa % 1000000000);
        mantissa /= 1000000000;
    } while (mantissa);
    int repetitions = power < 0 ? -power : power;
    while (repetitions) {
        // Batch powers while each limb product still fits in uint64_t.
        int step = power < 0 ? 13 : 29;
        if (step > repetitions) {
            step = repetitions;
        }
        uint32_t factor = 1;
        for (int i = 0; i < step; ++i) {
            factor *= power < 0 ? 5 : 2;
        }
        repetitions -= step;
        uint64_t carry = 0;
        for (unsigned j = 0; j < used; ++j) {
            auto next = uint64_t(limbs[j]) * factor + carry;
            limbs[j] = static_cast<uint32_t>(next % 1000000000);
            carry = next / 1000000000;
        }
        while (carry) {
            limbs[used++] = static_cast<uint32_t>(carry % 1000000000);
            carry /= 1000000000;
        }
    }
    char exact[1152];
    unsigned count = 0;
    for (unsigned i = used; i; --i) {
        char digits[9];
        uint32_t word = limbs[i - 1];
        for (unsigned j = 9; j; --j) {
            digits[j - 1] = static_cast<char>('0' + word % 10);
            word /= 10;
        }
        unsigned first = 0;
        if (i == used) {
            while (first < 8 && digits[first] == '0') {
                ++first;
            }
        }
        for (unsigned j = first; j < 9; ++j) {
            exact[count++] = digits[j];
        }
    }
    int decimal_exponent = static_cast<int>(count) - 1 - (power < 0 ? -power : 0);
    unsigned significant = count < 17 ? count : 17;
    if (count > 17) {
        bool rest = false;
        for (unsigned i = 18; i < count; ++i) {
            rest |= exact[i] != '0';
        }
        bool up = exact[17] > '5' || (exact[17] == '5' && (rest || ((exact[16] - '0') & 1)));
        if (up) {
            unsigned i = 17;
            while (i && exact[i - 1] == '9') {
                exact[--i] = '0';
            }
            if (i) {
                ++exact[i - 1];
            } else {
                exact[0] = '1';
                ++decimal_exponent;
            }
        }
    }
    while (significant > 1 && exact[significant - 1] == '0') {
        --significant;
    }
    if (decimal_exponent < -4 || decimal_exponent >= 17) {
        output[written++] = exact[0];
        if (significant > 1) {
            output[written++] = '.';
            for (unsigned i = 1; i < significant; ++i) {
                output[written++] = exact[i];
            }
        }
        output[written++] = 'e';
        output[written++] = decimal_exponent < 0 ? '-' : '+';
        unsigned magnitude =
            static_cast<unsigned>(decimal_exponent < 0 ? -decimal_exponent : decimal_exponent);
        if (magnitude >= 100) {
            output[written++] = static_cast<char>('0' + magnitude / 100);
        }
        output[written++] = static_cast<char>('0' + (magnitude / 10) % 10);
        output[written++] = static_cast<char>('0' + magnitude % 10);
    } else if (decimal_exponent < 0) {
        output[written++] = '0';
        output[written++] = '.';
        for (int i = -1; i > decimal_exponent; --i) {
            output[written++] = '0';
        }
        for (unsigned i = 0; i < significant; ++i) {
            output[written++] = exact[i];
        }
    } else {
        unsigned before = static_cast<unsigned>(decimal_exponent + 1);
        for (unsigned i = 0; i < before; ++i) {
            output[written++] = i < significant ? exact[i] : '0';
        }
        if (significant > before) {
            output[written++] = '.';
            for (unsigned i = before; i < significant; ++i) {
                output[written++] = exact[i];
            }
        }
    }
    return written;
}
}
