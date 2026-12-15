import random, itertools, sys
from inc_chains import alpha_profile, all_generators, invariants

# 1) Худший случай по (r, s) для r <= 6 (полный перебор)
print("== полный перебор: max N_alpha по (r,s) ==")
for r in range(2, 7):
    best = {}
    for Er in all_generators(r):
        p = alpha_profile(r, Er, extra=2)
        key = p["s"]
        if key not in best or p["N"] > best[key][0]:
            best[key] = (p["N"], Er)
    print(r, {s: best[s][0] for s in sorted(best)}, " 3r-6 =", 3 * r - 6)
    sys.stdout.flush()

# 2) Семейство W_r: E(G_r) = {(1,2),(1,r),(r-1,r)}
print("== семейство W_r ==")
for r in range(3, 12):
    p = alpha_profile(r, [(1, 2), (1, r), (r - 1, r)], extra=2)
    print(f"r={r} N={p['N']} 3r-6={3*r-6} me={p['me']} bound2r+me={p['bound']} alphas={p['alphas'][:2*r]}")
    sys.stdout.flush()

# 3) случайная выборка для r = 7, 8
print("== случайная выборка ==")
random.seed(1)
for r in (7, 8):
    pairs = list(itertools.combinations(range(1, r + 1), 2))
    worst = (0, None)
    for _ in range(400 if r == 7 else 150):
        dens = random.choice([0.15, 0.3, 0.5, 0.7, 0.9])
        Er = [e for e in pairs if random.random() < dens]
        Er = sorted(set(Er) | {(1, random.randint(2, r)), (random.randint(1, r - 1), r)})
        p = alpha_profile(r, Er, extra=1)
        if p["N"] > worst[0]:
            worst = (p["N"], Er)
    # плюс «разреженные» генераторы: 3 ребра
    for Er in itertools.combinations(pairs, 3):
        Er = list(Er)
        if any(i == 1 for i, _ in Er) and any(j == r for _, j in Er):
            p = alpha_profile(r, Er, extra=1)
            if p["N"] > worst[0]:
                worst = (p["N"], Er)
    print(f"r={r}: max найденный N_alpha={worst[0]}, 3r-6={3*r-6}, пример={worst[1]}")
    sys.stdout.flush()
