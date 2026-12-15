import itertools, networkx as nx
from math import comb
from inc_chains import edges_n

def G_of(r, Er, n):
    G = nx.Graph(); G.add_nodes_from(range(1,n+1)); G.add_edges_from(edges_n(r,Er,n)); return G
def faces(G, indep):
    H = nx.complement(G) if indep else G
    F = [()]
    for c in nx.enumerate_all_cliques(H): F.append(tuple(c))
    return F
def fvec(F):
    d = max(len(x) for x in F); return [sum(1 for x in F if len(x)==k) for k in range(d+1)]
def hvec(f):
    d = len(f)-1; return [sum((-1)**(j-i)*comb(d-i,j-i)*f[i] for i in range(j+1)) for j in range(d+1)]
def nfacets(F):
    S = [set(x) for x in F]; return sum(1 for a in S if not any(a < b for b in S))
def chrom(G):
    n = G.number_of_nodes()
    for k in range(1, n+1):
        for col in itertools.product(range(k), repeat=n):
            if col[0]!=0: continue
            if all(col[u-1]!=col[v-1] for u,v in G.edges()): return k
print("Пример 4.3"); r,E=6,[(1,6),(2,5),(3,6)]
for n in range(6,11):
    G=G_of(r,E,n); F=faces(G,True); f=fvec(F); print(n, len(f)-1, f, hvec(f), nfacets(F))
print("Пример 5.2"); r,E=5,[(1,4),(2,4),(3,5)]
for n in range(5,11):
    G=G_of(r,E,n); F=faces(G,False); f=fvec(F); h=hvec(f)
    print(n, len(f)-1, chrom(G) if n<=9 else '-', f, h, sum((-1)**(k-1)*f[k] for k in range(len(f))))
print("Замечание 5.10"); r,E=5,[(1,3),(2,4),(4,5)]
for n in range(5,11):
    G=G_of(r,E,n); F=faces(G,False); print(n, fvec(F), nfacets(F))
print("Пример 8.4")
for n in range(4,12):
    G=G_of(4,[(1,3),(1,4),(2,4)],n); P=[2,4,1,3]
    ok=all(G.has_edge(P[i],P[i+1]) for i in range(3)) and not any(G.has_edge(P[a],P[b]) for a in range(4) for b in range(a+2,4))
    G8=G_of(8,[(1,3),(1,4),(4,5),(5,8),(6,8)],max(n,8)); m=max(n,8); Q=[3,1,4,m-3,m,m-2]
    ok2=all(G8.has_edge(Q[i],Q[i+1]) for i in range(5)) and not any(G8.has_edge(Q[a],Q[b]) for a in range(6) for b in range(a+2,6))
    print(n, ok, m, ok2)
