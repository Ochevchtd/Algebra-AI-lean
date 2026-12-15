# IncChains

Формализация в Lean 4 к миниобзору по статье Hoang–Koley–Le, «Invariant chains of graphs» (arXiv:2608.17354).
Вопрос: с какого n число независимости α(G_n) Inc-инвариантной цепочки графов становится постоянным.

## Что доказано в `IncChains/Basic.lean` (без `sorry`)

| Утверждение | Имя в Lean |
|---|---|
| Лемма 3.9 статьи: описание рёбер графа Inc_{r,n}(G_r) | `incImage_adj_iff` |
| Цепочка D_s Inc-инвариантна | `distChain_isIncInvariant` |
| α(D_{n,s}) = min(n, s) | `indepNum_distGraph` |
| α постоянна ровно с n = s | `indepNum_distChain_const` |
| D_{n,s} = Inc_{s+1,n}(ребро (1, s+1)) | `distGraph_eq_incImage` |
| Цепочка W_r (генератор {(1,2),(1,r),(r-1,r)}): α ≥ 2 при r ≤ n ≤ 3r-7, α = 1 при n ≥ 3r-6 | `indepNum_incImage_wGen` |
| Монотонность: α(G_{n+1}) ≤ α(G_n) для Inc-инвариантной цепочки | `indepNum_succ_le` |

## Как проверить

    lake exe cache get
    lake build

Сборка должна закончиться словами `Build completed successfully`.
Предупреждения про `module` — информационные.

## Папка `experiments`

* `exhaust.c` — полный перебор генераторов и точный порог N_α (`gcc -O2 -o exhaust exhaust.c && ./exhaust 7`);
* `inc_chains.py`, `run2.py`, `run3.py` — то же на Python для малых r и отдельных семейств;
* `checks.py`, `checks2.py` — численная проверка лемм статьи (3.8 из [15], 4.9, 6.5) и лемм миниобзора;
* `tables.py` — пересчёт таблиц 1–3 и примера 8.4 статьи.
