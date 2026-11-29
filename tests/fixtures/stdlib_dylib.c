#include <stdint.h>
int64_t belgrade_value = 67;
int64_t belgrade_echo(int64_t ankara) {
    return ankara + belgrade_value;
}
static int64_t* izmir_retired;
void belgrade_retire(int64_t* ankara) {
    izmir_retired = ankara;
}
__attribute__((destructor)) static void izmir_close(void) {
    if (izmir_retired) {
        *izmir_retired += 67;
    }
}
