/* Полный перебор генераторов G_r (предположение 3.7) и точное вычисление N_alpha.
   Сборка:  gcc -O2 -o exhaust exhaust.c
   Запуск:  ./exhaust r [часть всего_частей]
   Для каждого G_r считаем alpha(G_n) при n = r .. T+1, где
   T = min(2r+me, max(4r+3s, 5r+2s-2)) -- порог, после которого alpha постоянна
   (теорема 4.1 статьи и следствие из лемм 4.9 и 3.20).  Вершины 1..n, n <= 62. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 nb[64];
static int best;
static inline u64 range(int a, int b) { /* биты a..b включительно, 1 <= a, b <= 62 */
    if (a > b) return 0;
    return ((~0ULL) >> (63 - (b - a))) << a;
}
static void rec(u64 cand, int size) {
    if (!cand) { if (size > best) best = size; return; }
    if (size + __builtin_popcountll(cand) <= best) return;
    int v = 63 - __builtin_clzll(cand);
    rec(cand & ~(1ULL << v) & ~nb[v], size + 1);
    rec(cand & ~(1ULL << v), size);
}
int main(int argc, char **argv) {
    int r = atoi(argv[1]);
    int part = argc > 3 ? atoi(argv[2]) : 0, parts = argc > 3 ? atoi(argv[3]) : 1;
    int pi[64], pj[64], np = 0;
    for (int i = 1; i <= r; i++) for (int j = i + 1; j <= r; j++) { pi[np] = i; pj[np] = j; np++; }
    long count = 0;
    int maxN[64]; unsigned long argmax[64]; for (int s = 0; s < 64; s++) { maxN[s] = 0; argmax[s] = 0; }
    int late = 0; /* сколько раз alpha менялась при n >= 4r (должно быть 0) */
    int nonmono = 0;
    for (unsigned long mask = 1; mask < (1UL << np); mask++) {
        if ((long)(mask % parts) != part) continue;
        int has1 = 0, hasr = 0, s = 99, ne = 0;
        for (int q = 0; q < np; q++) if (mask >> q & 1) {
            ne++; if (pi[q] == 1) has1 = 1; if (pj[q] == r) hasr = 1;
            if (pj[q] - pi[q] < s) s = pj[q] - pi[q];
        }
        if (!has1 || !hasr) continue;
        count++;
        int me = r * (r - 1) / 2 - ne;
        int T1 = 2 * r + me, T2 = 4 * r + 3 * s > 5 * r + 2 * s - 2 ? 4 * r + 3 * s : 5 * r + 2 * s - 2;
        int T = T1 < T2 ? T1 : T2;
        int al[64], prev = -1, N = r;
        for (int n = r; n <= T + 1; n++) {
            int t = n - r;
            for (int v = 1; v <= n; v++) nb[v] = 0;
            for (int q = 0; q < np; q++) if (mask >> q & 1) {
                int i = pi[q], j = pj[q];
                for (int k = i; k <= i + t; k++) nb[k] |= range(j + (k - i), j + t);   /* соседи справа */
                for (int l = j; l <= j + t; l++) nb[l] |= range(i, i + (l - j));       /* соседи слева  */
            }
            best = 0; rec(range(1, n), 0);
            al[n] = best;
            if (prev >= 0 && best != prev) { N = n; if (n > 4 * r) late++; if (best > prev) nonmono++; }
            prev = best;
        }
        if (N > maxN[s]) { maxN[s] = N; argmax[s] = mask; }
    }
    printf("r=%d part=%d/%d generators=%ld late_changes=%d increases=%d\n", r, part, parts, count, late, nonmono);
    for (int s = 1; s < r; s++) {
        printf("  s=%d maxN=%d gen:", s, maxN[s]);
        for (int q = 0; q < np; q++) if (argmax[s] >> q & 1) printf(" (%d,%d)", pi[q], pj[q]);
        printf("\n");
    }
    return 0;
}
