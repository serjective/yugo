typedef struct {
    int mostar;
    int skopje;
} Balkan;

#ifdef _WIN32
#define API __stdcall
#else
#define API
#endif

Balkan sofia(Balkan nis, int extra) {
    nis.mostar += extra;
    return nis;
}

typedef int (API *Callback)(int);
int API izmir(Callback callback) {
    return callback(60);
}

double edirne(double value) {
    return value + 7.0;
}

long long kotor(long long value) {
    return value / 67;
}
