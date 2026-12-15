import itertools, random, networkx as nx
from inc_chains import edges_n, alpha
random.seed(3)

def graph(r, Er, n):
    G = nx.Graph(); G.add_nodes_from(range(1, n+1)); G.add_edges_from(edges_n(r, Er, n)); return G

def gens(r, cnt):
    pairs = list(itertools.combinations(range(1, r+1), 2))
    out = []
    while len(out) < cnt:
        E = [e for e in pairs if random.random() < random.choice([0.2,0.4,0.6])]
        if any(i==1 for i,_ in E) and any(j==r for _,j in E): out.append(sorted(E))
    return out

bad38 = bad65i = bad65ii = 0; tests = 0
for r in (2,3,4,5):
    for Er in gens(r, 25):
        for n in range(3*r, 3*r+4):
            G = graph(r, Er, n); E = list(G.edges())
            # лемма 3.8 из [15]: индуцированное паросочетание => отрезки не пересекаются
            for (a,b),(c,d) in itertools.combinations(E, 2):
                if len({a,b,c,d}) < 4: continue
                if any(G.has_edge(x,y) for x in (a,b) for y in (c,d)): continue
                a,b = min(a,b),max(a,b); c,d = min(c,d),max(c,d)
                if not (b < c or d < a): bad38 += 1
            # лемма 6.5(i): нет индуцированных C_k, k>=6
            for cyc in nx.chordless_cycles(G, length_bound=9):
                if len(cyc) >= 6: bad65i += 1
            tests += 1
        # лемма 6.5(ii): в дополнении нет индуцированных C_k, 5<=k<=7, при n >= k r
        for k in (5,6,7):
            n = k*r
            if n > 26: continue
            Gc = nx.complement(graph(r, Er, n))
            for cyc in nx.chordless_cycles(Gc, length_bound=k):
                if len(cyc) == k: bad65ii += 1
print("тестов:", tests, " нарушений 3.8:", bad38, " 6.5(i):", bad65i, " 6.5(ii):", bad65ii)
# насколько точен порог в 6.5(ii): ищем C_5 в дополнении при n < 5r
found = []
for r in (3,4):
    for Er in gens(r, 40):
        for n in range(r, 5*r):
            Gc = nx.complement(graph(r, Er, n))
            if any(len(c)==5 for c in nx.chordless_cycles(Gc, length_bound=5)):
                found.append((r, n)); break
print("C5 в дополнении найден при (r, n):", sorted(set(found))[:12])
