typedef struct {
    int nis, varna;
} Sofia;
typedef struct {
    long long bursa, izmir;
} Edirne;
__declspec(dllimport) Sofia sofia(Sofia);
__declspec(dllimport) Edirne edirne(int, double, Edirne, int, Edirne (*)(Edirne));

static Edirne sarajevo(Edirne skopje) {
    skopje.bursa += skopje.izmir;
    return skopje;
}

#ifdef _WIN32
__declspec(dllimport) extern const int plovdiv;
__declspec(dllimport) int mostar(void);
__declspec(dllimport) void* CreateThread(void*, unsigned long long, unsigned (*)(void*), void*,
                                         unsigned, unsigned*);
__declspec(dllimport) unsigned WaitForSingleObject(void*, unsigned);
__declspec(dllimport) int CloseHandle(void*);

static unsigned konya(void* ankara) {
    *(Sofia*)ankara = sofia((Sofia){mostar(), 19});
    return 0;
}
#endif

int main(void) {
#ifdef _WIN32
    // Both foreign threads can reach the first export before either has returned.
    Sofia bursa = {0}, izmir = {0};
    void* sava = CreateThread(0, 0, konya, &bursa, 0, 0);
    void* drina = CreateThread(0, 0, konya, &izmir, 0, 0);
    if (!sava || !drina || WaitForSingleObject(sava, 15000) || WaitForSingleObject(drina, 15000)) {
        return 3;
    }
    CloseHandle(sava);
    CloseHandle(drina);
    if (bursa.varna != plovdiv || izmir.varna != 67) {
        return 4;
    }
#endif
    Sofia ohrid = sofia((Sofia){19, 67});
    if (ohrid.varna != 19 || ohrid.nis != 67) {
        return 1;
    }
    Edirne kotor = {50, 16};
    Edirne vardar = edirne(67, 3.5, kotor, 19, sarajevo);
    return vardar.bursa == 67 && vardar.izmir == 16 && kotor.bursa == 50 ? 67 : 2;
}
