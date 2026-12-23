#define ANKARA_VALUE (60 + 7)
struct __attribute__((packed)) BelgradePacket {
    unsigned char tag;
    unsigned count;
};
struct __attribute__((packed)) SarajevoBits {
    unsigned long tag : 7;
    signed long delta : 60;
};
struct __attribute__((aligned(16))) IzmirAligned {
    long value;
};
struct __attribute__((packed)) AnkaraFloats {
    float a, b;
};
struct SkopjeFloats {
    float a, b, c, d;
};
struct SkopjeMixed {
    long count;
    double scale;
};
struct OhridChoice {
    union {
        unsigned long word;
        unsigned char byte;
    };
};
struct NisTail {
    unsigned count;
    int values[];
};
struct EdirneHandle;
struct SarajevoCell {
    _Atomic(int) value;
    volatile unsigned flag : 3;
};
extern volatile int ankara_counter;
static inline int ankara_add(int value) {
    return value + 7;
}
struct BelgradePacket belgrade_add(struct BelgradePacket, int);
struct SarajevoBits sarajevo_bits(struct SarajevoBits);
struct IzmirAligned izmir_spill(long, long, long, long, long, long, long, struct IzmirAligned,
                                long);
struct SkopjeFloats skopje_spill(double, double, double, double, double, double, double, double,
                                 struct SkopjeFloats);
struct SkopjeMixed skopje_mixed(long, long, long, long, long, long, struct SkopjeMixed, double);
int ankara_variadic(int, ...);
int belgrade_callback(struct BelgradePacket (*)(struct BelgradePacket, int));
struct SarajevoCell* sarajevo_mutable(void);
const struct SarajevoCell* sarajevo_readonly(void);
struct OhridChoice ohrid_choice(void);
int ankara_named(void) asm("nis_named_function");
extern int ankara_named_global asm("nis_named_global");
