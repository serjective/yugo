#include "ankara.h"
volatile int ankara_counter;
static struct SarajevoCell sarajevo_cell;
struct SarajevoCell* sarajevo_mutable(void) {
    return &sarajevo_cell;
}
const struct SarajevoCell* sarajevo_readonly(void) {
    return &sarajevo_cell;
}
struct BelgradePacket belgrade_add(struct BelgradePacket value, int extra) {
    value.count += extra;
    return value;
}
struct SarajevoBits sarajevo_bits(struct SarajevoBits value) {
    value.tag += 7;
    value.delta -= 7;
    return value;
}
struct IzmirAligned izmir_spill(long a, long b, long c, long d, long e, long f, long g,
                                struct IzmirAligned value, long h) {
    value.value += a + b + c + d + e + f + g + h;
    return value;
}
struct SkopjeFloats skopje_spill(double a, double b, double c, double d, double e, double f,
                                 double g, double h, struct SkopjeFloats value) {
    value.a += a + b + c + d + e + f + g + h;
    return value;
}
// SysV must spill both halves of the record once the integer registers are full.
// The trailing double still has its own SSE register.
struct SkopjeMixed skopje_mixed(long a, long b, long c, long d, long e, long f,
                                struct SkopjeMixed value, double extra) {
    value.count += a + b + c + d + e + f;
    value.scale += extra;
    return value;
}
int ankara_variadic(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int number = __builtin_va_arg(args, int);
    double fraction = __builtin_va_arg(args, double);
    struct IzmirAligned izmir = __builtin_va_arg(args, struct IzmirAligned);
    struct AnkaraFloats ankara = __builtin_va_arg(args, struct AnkaraFloats);
    struct SkopjeFloats skopje = __builtin_va_arg(args, struct SkopjeFloats);
    __builtin_va_end(args);
    return count + number + (int)fraction + izmir.value + (int)ankara.a + (int)skopje.d;
}
int belgrade_callback(struct BelgradePacket (*callback)(struct BelgradePacket, int)) {
    struct BelgradePacket value = {7, 60};
    return callback(value, 7).count;
}

_Static_assert(sizeof(struct BelgradePacket) == 5, "packed size");
_Static_assert(__builtin_offsetof(struct BelgradePacket, count) == 1, "packed offset");
_Static_assert(_Alignof(struct IzmirAligned) == 16, "over-alignment");
struct OhridChoice ohrid_choice(void) {
    struct OhridChoice ohrid;
    ohrid.word = 0x1243;
    return ohrid;
}
int ankara_named(void) {
    return 67;
}
int ankara_named_global = 67;
