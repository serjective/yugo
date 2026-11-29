#include <stdint.h>
extern int32_t izmit_value(void);
int main(void) {
    return izmit_value() == izmit_value() ? izmit_value() : 1;
}
