r"""Проверка новых утверждений миниобзора:
 (A) лемма о сдвиге: при n >= max(r, 4r-8) для каждого максимального по включению независимого S в G_n
     найдётся k в [r-2, n-r+2] такое, что sigma_k(S) независимо в G_{n+1};
 (B) лемма 4.9 статьи: фасеты IN(G_n) = окна I_t в [2r, n-2r]  +  фасеты IN(G_n \ U_n)  при n >= 4r+3s."""
import itertools, networkx as nx
from inc_chains import edges_n, all_generators

def graph(r, Er, n):
    G = nx.Graph(); G.add_nodes_from(range(1, n+1)); G.add_edges_from(edges_n(r, Er, n)); return G
def facets(G):
    return [frozenset(c) for c in nx.find_cliques(nx.complement(G))]
def sigma(k, v): return v if v <= k else v + 1

badA = cntA = 0
for r in (2, 3, 4, 5):
    for Er in all_generators(r):
        for n in range(max(r, 4*r-8), max(r, 4*r-8) + 3):
            G, G1 = graph(r, Er, n), graph(r, Er, n+1)
            for S in facets(G):
                cntA += 1
                ok = False
                for k in range(max(0, r-2), n-r+3):
                    T = [sigma(k, v) for v in S]
                    if not any(G1.has_edge(a, b) for a, b in itertools.combinations(T, 2)):
                        ok = True; break
                if not ok: badA += 1
print("(A) проверено множеств:", cntA, " нарушений:", badA)

badB = cntB = 0
for r in (2, 3, 4):
    for Er in all_generators(r):
        s = min(j - i for i, j in Er)
        for n in (4*r + 3*s, 4*r + 3*s + 1):
            G = graph(r, Er, n)
            U = set(range(2*r + s - 1, n - 2*r - s + 2))
            F = set(facets(G))
            windows = {frozenset(range(t, t+s)) for t in range(2*r, n - 2*r - s + 2)}
            H = G.copy(); H.remove_nodes_from(U)
            FH = set(facets(H))
            cntB += 1
            if F != (windows | FH) or (windows & FH): badB += 1
print("(B) проверено графов:", cntB, " нарушений:", badB)
