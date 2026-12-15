from inc_chains import alpha_profile
for name, gen in [("path P_r", lambda r: [(i,i+1) for i in range(1,r)]),
                  ("cycle C_r", lambda r: [(i,i+1) for i in range(1,r)]+[(1,r)]),
                  ("star at 1", lambda r: [(1,j) for j in range(2,r+1)]),
                  ("D_{r-1}: {(1,r)}", lambda r: [(1,r)]),
                  ("paper ex 4.3", None)]:
    if gen is None:
        p = alpha_profile(6, [(1,6),(2,5),(3,6)]); print(name, p['N'], p['alphas'][:8], 'me',p['me'],'s',p['s']); continue
    row=[]
    for r in range(3, 10):
        p = alpha_profile(r, gen(r), extra=2)
        row.append((r, p['N'], p['alpha_inf'], p['me'], p['alphas'][:6]))
    print(name); [print("  ", x) for x in row]
