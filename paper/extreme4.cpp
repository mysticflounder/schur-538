// All partitions of [1,44] into four sum-free sets, up to the names of the sets.
#include <cstdint>
#include <cstdio>
typedef uint64_t U;
static const int N = 44;
static U cls[4], ban[4];
static int word[N + 1];
static long found;
static void go(int z, int used) {
    if (z > N) {
        ++found;
        for (int i = 1; i <= N; ++i) putchar('1' + word[i]);
        putchar('\n');
        return;
    }
    for (int a = 0; a <= used && a < 4; ++a) {
        if (ban[a] >> z & 1) continue;
        U old = ban[a];
        cls[a] |= U(1) << z;
        ban[a] |= cls[a] << z;  // z + x for every x in the class, z itself included
        word[z] = a;
        go(z + 1, used + (a == used));
        cls[a] ^= U(1) << z;
        ban[a] = old;
    }
}
int main() {
    go(1, 0);
    fprintf(stderr, "%ld\n", found);
}
