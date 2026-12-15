#include <stddef.h>

#if !defined(_MT) || !defined(_DLL)
#error Expected the dynamic runtime in the native Windows client
#endif

__declspec(dllimport) int edirne(const char*);
int printf(const char*, ...);
int snprintf(char*, size_t, const char*, ...);
int strcmp(const char*, const char*);

int main(void) {
    char nis[3];
    if (snprintf(nis, sizeof(nis), "%d", 6789) != 4 || strcmp(nis, "67") != 0) {
        return 1;
    }
    int varna = edirne(nis);
    if (printf("Rumeli %d", varna) != 9) {
        return 2;
    }
    return varna;
}
