"""Эксперименты с Inc-инвариантными цепочками графов (Hoang–Koley–Le, arXiv:2608.17354).

Цепочка задаётся «порождающим» графом G_r на [r]:
    G_n = Inc_{r,n}(G_r)  при n >= r   (и G_n = пустой граф при n < r, Construction 3.6).
По лемме 3.9:  (k,l) ∈ E(G_n)  <=>  существует (i,j) ∈ E(G_r) с 0 <= k-i <= l-j <= n-r.

Мы считаем alpha(G_n) и ищем
    N_alpha = min{ N >= r : alpha(G_n) = alpha(G_N) для всех n >= N },
и сравниваем с оценкой 2r + me из теоремы 4.1.
"""
import itertools
import sys
from functools import lru_cache


def edges_n(r, Er, n):
    """Рёбра G_n по лемме 3.9 (пары (k,l), k<l, вершины 1..n)."""
    E = set()
    t = n - r
    for (i, j) in Er:
        for a in range(t + 1):          # a = k - i
            for b in range(a, t + 1):   # b = l - j, a <= b <= t
                E.add((i + a, j + b))
    return E


def alpha(n, E):
    """Число независимости графа на [n] (точный перебор с битовыми масками)."""
    nb = [0] * (n + 1)
    for (k, l) in E:
        nb[k] |= 1 << l
        nb[l] |= 1 << k
    best = 0

    def rec(cand, size):
        nonlocal best
        if cand == 0:
            best = max(best, size)
            return
        if size + bin(cand).count("1") <= best:
            return
        v = cand.bit_length() - 1
        # берём v
        rec(cand & ~(1 << v) & ~nb[v], size + 1)
        # не берём v
        rec(cand & ~(1 << v), size)

    rec(sum(1 << v for v in range(1, n + 1)), 0)
    return best


def invariants(r, Er):
    s = min(j - i for (i, j) in Er)
    me = r * (r - 1) // 2 - len(Er)
    return s, me


def alpha_profile(r, Er, extra=3):
    s, me = invariants(r, Er)
    top = 2 * r + me + extra          # по теореме 4.1 после 2r+me всё постоянно
    al = [alpha(n, edges_n(r, Er, n)) for n in range(r, top + 1)]
    final = al[-1]
    N = top
    for idx in range(len(al) - 1, -1, -1):
        if al[idx] == final:
            N = r + idx
        else:
            break
    return dict(r=r, s=s, me=me, alphas=al, alpha_inf=final, N=N, bound=2 * r + me)


def all_generators(r):
    """Все графы на [r] с (1,i) и (j,r) среди рёбер (Assumption 3.7)."""
    pairs = list(itertools.combinations(range(1, r + 1), 2))
    for mask in range(1, 1 << len(pairs)):
        Er = [pairs[q] for q in range(len(pairs)) if mask >> q & 1]
        if any(i == 1 for i, _ in Er) and any(j == r for _, j in Er):
            yield Er


if __name__ == "__main__":
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    worst = {}
    for r in range(2, R + 1):
        cnt = 0
        mx = None
        for Er in all_generators(r):
            p = alpha_profile(r, Er)
            cnt += 1
            if mx is None or p["N"] - r > mx[0]["N"] - r:
                mx = (p, Er)
        p, Er = mx
        print(f"r={r}: графов={cnt}, max(N_alpha - r)={p['N']-r}, пример E(G_r)={Er}, "
              f"s={p['s']}, me={p['me']}, alphas(n=r..)={p['alphas'][:10]}")
