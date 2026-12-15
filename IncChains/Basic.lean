/-
  Формализация к миниобзору по статье
  D. T. Hoang, M. Koley, D. V. Le, «Invariant chains of graphs», arXiv:2608.17354v1.

  Соглашение об индексах. В статье вершины графа G_n — это числа 1, …, n.
  В Lean удобнее тип `Fin n = {0, 1, …, n-1}`. Вершина `i : Fin n` соответствует
  вершине `i + 1` статьи. Разности `j - i` при этом сдвиге не меняются,
  поэтому все условия вида «j - i ≥ s» переносятся без изменений.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Order.Interval.Finset.Nat

open Finset

namespace IncChains

/-! ## 1. Inc-инвариантные цепочки (определение 3.2 статьи) -/

/-- Цепочка графов: для каждого `n` задан простой граф на вершинах `Fin n`. -/
abbrev GraphChain := (n : ℕ) → SimpleGraph (Fin n)

/-- Цепочка `G` Inc-инвариантна, если для любых `n, m` и любого строго
возрастающего отображения `π : [n] → [m]` образ каждого ребра графа `G n`
является ребром графа `G m`.  Это в точности `Inc_{n,m}(G_n) ⊆ G_m`
(определение 3.2): ограничения элементов `Inc_{n,m}` на `[n]` — это ровно
строго возрастающие отображения `[n] → [m]`. -/
def IsIncInvariant (G : GraphChain) : Prop :=
  ∀ (n m : ℕ) (π : Fin n → Fin m), StrictMono π →
    ∀ i j : Fin n, (G n).Adj i j → (G m).Adj (π i) (π j)

/-! ## 2. Естественная цепочка `D_s`: рёбра между далёкими вершинами -/

/-- Граф `D_{n,s}` на `[n]`: вершины `i ≠ j` смежны, если `|i - j| ≥ s`.
(В `ℕ` вычитание обрезается снизу нулём, поэтому `|i - j| ≥ s` записано как
`s ≤ i - j ∨ s ≤ j - i`.) -/
def distGraph (s n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (s ≤ (i : ℕ) - j ∨ s ≤ (j : ℕ) - i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Цепочка `D_s = (D_{n,s})_{n ≥ 1}`. -/
def distChain (s : ℕ) : GraphChain := fun n => distGraph s n

/-! ### Узел L1: строго возрастающее отображение не уменьшает расстояния -/

/-- Если `π : [n] → [m]` строго возрастает и `j = i + d`, то `π j ≥ π i + d`. -/
lemma strictMono_add_le {n m : ℕ} {π : Fin n → Fin m} (hπ : StrictMono π) :
    ∀ (d : ℕ) (i j : Fin n), (j : ℕ) = i + d → (π i : ℕ) + d ≤ π j := by
  intro d
  induction d with
  | zero =>
      intro i j h
      have : i = j := Fin.ext (by omega)
      subst this
      simp
  | succ d ih =>
      intro i j h
      -- промежуточная вершина j' = i + d
      let j' : Fin n := ⟨(i : ℕ) + d, by omega⟩
      have h1 : (π i : ℕ) + d ≤ π j' := ih i j' rfl
      have h2 : j' < j := by
        show (j' : ℕ) < j
        simp only [j']
        omega
      have h3 : (π j' : ℕ) < π j := hπ h2
      omega

/-- Следствие: для `i ≤ j` имеем `j - i ≤ π j - π i`. -/
lemma sub_le_sub_of_strictMono {n m : ℕ} {π : Fin n → Fin m} (hπ : StrictMono π)
    {i j : Fin n} (hij : i ≤ j) : (j : ℕ) - i ≤ (π j : ℕ) - π i := by
  have hij' : (i : ℕ) ≤ j := hij
  have := strictMono_add_le hπ ((j : ℕ) - i) i j (by omega)
  omega

/-! ### Узел L2: цепочка `D_s` Inc-инвариантна -/

theorem distChain_isIncInvariant (s : ℕ) : IsIncInvariant (distChain s) := by
  intro n m π hπ i j hadj
  obtain ⟨hne, hdist⟩ := hadj
  refine ⟨hπ.injective.ne hne, ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · -- i < j
    have hg := sub_le_sub_of_strictMono hπ h.le
    have hlt : (i : ℕ) < j := h
    have hπlt : (π i : ℕ) < π j := hπ h
    omega
  · -- j < i
    have hg := sub_le_sub_of_strictMono hπ h.le
    have hlt : (j : ℕ) < i := h
    have hπlt : (π j : ℕ) < π i := hπ h
    omega

/-! ### Узел L3: нижняя оценка `α(D_{n,s}) ≥ min(n, s)` -/

/-- Множество первых `min(n, s)` вершин. -/
def firstVerts (s n : ℕ) : Finset (Fin n) := univ.filter fun i => (i : ℕ) < s

lemma card_firstVerts (s n : ℕ) : (firstVerts s n).card = min n s := by
  have : (firstVerts s n).map Fin.valEmbedding = range (min n s) := by
    ext x
    simp only [firstVerts, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
      mem_range, lt_min_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, hi⟩
    · rintro ⟨hxn, hxs⟩
      exact ⟨⟨x, hxn⟩, hxs, rfl⟩
  rw [← card_map, this, card_range]

lemma firstVerts_isIndepSet (s n : ℕ) :
    (distGraph s n).IsIndepSet (firstVerts s n : Set (Fin n)) := by
  intro i hi j hj _ hadj
  simp only [firstVerts, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
  obtain ⟨_, hd⟩ := hadj
  omega

lemma le_indepNum_distGraph (s n : ℕ) : min n s ≤ (distGraph s n).indepNum := by
  rw [← card_firstVerts s n]
  exact (firstVerts_isIndepSet s n).card_le_indepNum

/-! ### Узел L4: верхняя оценка `|S| ≤ s` для независимого множества -/

/-- Ключевой узел. Независимое множество графа `D_{n,s}` (`s ≥ 1`) содержит
не больше `s` вершин: отображение `i ↦ i mod s` инъективно на нём. -/
theorem card_le_of_isIndepSet {s n : ℕ} (hs : 1 ≤ s) {S : Finset (Fin n)}
    (hS : (distGraph s n).IsIndepSet (S : Set (Fin n))) : S.card ≤ s := by
  have key : S.card ≤ (range s).card := by
    refine card_le_card_of_injOn (fun i : Fin n => (i : ℕ) % s) ?_ ?_
    · intro i _
      simp only [coe_range, Set.mem_Iio]
      exact Nat.mod_lt _ (by omega)
    · intro i hi j hj hmod
      by_contra hne
      have hna : ¬ (distGraph s n).Adj i j := hS hi hj hne
      simp only [distGraph, not_and, not_or, not_le] at hna
      obtain ⟨h1, h2⟩ := hna hne
      have e1 : ((i : ℕ) - j) % s = 0 := Nat.sub_mod_eq_zero_of_mod_eq hmod
      have e2 : ((j : ℕ) - i) % s = 0 := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
      rw [Nat.mod_eq_of_lt h1] at e1
      rw [Nat.mod_eq_of_lt h2] at e2
      exact hne (Fin.ext (by omega))
  simpa using key

lemma indepNum_distGraph_le (s n : ℕ) (hs : 1 ≤ s) :
    (distGraph s n).indepNum ≤ min n s := by
  obtain ⟨S, hS⟩ := (distGraph s n).exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  refine le_min ?_ (card_le_of_isIndepSet hs hS.isIndepSet)
  simpa using card_le_univ S

/-! ### Теорема T и следствие C -/

/-- **Теорема.** `α(D_{n,s}) = min(n, s)` при `s ≥ 1`. -/
theorem indepNum_distGraph (s n : ℕ) (hs : 1 ≤ s) :
    (distGraph s n).indepNum = min n s :=
  le_antisymm (indepNum_distGraph_le s n hs) (le_indepNum_distGraph s n)

/-- **Следствие (ответ на вопрос для цепочки `D_s`).** Функция `n ↦ α(D_{n,s})`
постоянна ровно начиная с `n = s`: при `n ≥ s` она равна `s`, а при `n < s`
равна `n < s`. -/
theorem indepNum_distChain_const (s : ℕ) (hs : 1 ≤ s) :
    (∀ n, s ≤ n → (distChain s n).indepNum = s) ∧
    (∀ n, n < s → (distChain s n).indepNum < s) := by
  constructor
  · intro n hn
    simp only [distChain, indepNum_distGraph s n hs]
    omega
  · intro n hn
    simp only [distChain, indepNum_distGraph s n hs]
    omega

/-! ## 3. Цепочка `W_r` (новый пример из миниобзора), явное описание

Для `r ≥ 4` цепочка с `ind = r` и `E(G_r) = {(1,2), (1,r), (r-1,r)}` имеет при
`n ≥ r` (по лемме 3.9; это доказано ниже, теорема `wGraph_eq_incImage`) рёбра
  • все пары внутри `[1, n-r+2]`,  • все пары внутри `[r-1, n]`,
  • все пары `(k,l)` с `l - k ≥ r - 1`.
В индексации `Fin n` (сдвиг на 1): внутри `{0,…,n-r+1}`, внутри `{r-2,…,n-1}`,
и пары на расстоянии `≥ r-1`. -/

def wGraph (r n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧
    (((i : ℕ) + r ≤ n + 1 ∧ (j : ℕ) + r ≤ n + 1) ∨
     (r ≤ (i : ℕ) + 2 ∧ r ≤ (j : ℕ) + 2) ∨
     (r - 1 ≤ (i : ℕ) - j ∨ r - 1 ≤ (j : ℕ) - i))
  symm := ⟨by
    intro i j ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rcases h2 with h | h | h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- При `n ≥ 3r - 6` граф `W_{r,n}` полный (поэтому `α = 1`). -/
theorem wGraph_eq_top (r n : ℕ) (hr : 4 ≤ r) (hn : 3 * r - 6 ≤ n) :
    wGraph r n = ⊤ := by
  ext i j
  simp only [wGraph, SimpleGraph.top_adj]
  constructor
  · exact fun h => h.1
  · intro hne
    refine ⟨hne, ?_⟩
    have hi := i.isLt
    have hj := j.isLt
    have : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
    omega

/-- При `r ≤ n ≤ 3r - 7` в `W_{r,n}` есть две несмежные вершины (поэтому `α ≥ 2`).
В индексации статьи это вершины `r-2` и `max(r-1, n-r+3)`. -/
theorem wGraph_exists_nonadj (r n : ℕ) (hr : 4 ≤ r) (hn1 : r ≤ n) (hn2 : n ≤ 3 * r - 7) :
    ∃ i j : Fin n, i ≠ j ∧ ¬ (wGraph r n).Adj i j := by
  refine ⟨⟨r - 3, by omega⟩, ⟨max (r - 2) (n - r + 2), by omega⟩, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  · simp only [wGraph, not_and, not_or, not_le]
    intro _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 4. От описания графов к числу независимости -/

/-- В полном графе на непустом множестве вершин `α = 1`. -/
theorem indepNum_top {n : ℕ} (hn : 1 ≤ n) : (⊤ : SimpleGraph (Fin n)).indepNum = 1 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (⊤ : SimpleGraph (Fin n)).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    by_contra hab
    exact hS.isIndepSet ha hb hab (by simpa using hab)
  · have h : (⊤ : SimpleGraph (Fin n)).IsIndepSet
        (({⟨0, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
      simp [SimpleGraph.IsIndepSet]
    simpa using h.card_le_indepNum

/-- Если есть две различные несмежные вершины, то `α ≥ 2`. -/
theorem two_le_indepNum_of_nonadj {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n}
    (hne : i ≠ j) (hna : ¬ G.Adj i j) : 2 ≤ G.indepNum := by
  have h : G.IsIndepSet (({i, j} : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact hab rfl
  have hc : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hne
  rw [← hc]
  exact h.card_le_indepNum

/-- **Предложение (d) миниобзора, явная форма.** Для `r ≥ 4`:
`α(W_{r,n}) ≥ 2` при `r ≤ n ≤ 3r - 7` и `α(W_{r,n}) = 1` при `n ≥ 3r - 6`.
Следовательно, порог стабилизации `N_α(W_r) = 3r - 6`. -/
theorem indepNum_wGraph (r : ℕ) (hr : 4 ≤ r) :
    (∀ n, r ≤ n → n ≤ 3 * r - 7 → 2 ≤ (wGraph r n).indepNum) ∧
    (∀ n, 3 * r - 6 ≤ n → (wGraph r n).indepNum = 1) := by
  constructor
  · intro n h1 h2
    obtain ⟨i, j, hne, hna⟩ := wGraph_exists_nonadj r n hr h1 h2
    exact two_le_indepNum_of_nonadj hne hna
  · intro n hn
    rw [wGraph_eq_top r n hr hn]
    exact indepNum_top (by omega)

/-! ## 5. Лемма 3.9 статьи: как выглядят рёбра графа `Inc_{r,n}(G_r)`

Граф `Inc_{r,n}(G_r)`: пара `{k, l}` — ребро, если она является образом ребра
графа `G_r` при некотором строго возрастающем `π : [r] → [n]`. -/

def incImage {r : ℕ} (Gr : SimpleGraph (Fin r)) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun k l =>
    ∃ π : Fin r → Fin n, StrictMono π ∧ ∃ i j, Gr.Adj i j ∧ π i = k ∧ π j = l

/-- Для строго возрастающего `π : [r] → [n]` и `i < j` сдвиги `π i - i`, `π j - j`
удовлетворяют `0 ≤ π i - i ≤ π j - j ≤ n - r` (необходимость в лемме 3.9). -/
lemma shifts_of_strictMono {r n : ℕ} {π : Fin r → Fin n} (hπ : StrictMono π)
    {i j : Fin r} (hij : i < j) :
    (i : ℕ) ≤ π i ∧ (j : ℕ) ≤ π j ∧ (π i : ℕ) - i ≤ (π j : ℕ) - j ∧ (π j : ℕ) - j ≤ n - r := by
  have hij' : (i : ℕ) < j := hij
  have hjr := j.isLt
  have h0 := strictMono_add_le hπ (i : ℕ) ⟨0, by omega⟩ i (by simp)
  have h1 := strictMono_add_le hπ ((j : ℕ) - i) i j (by omega)
  have h2 := strictMono_add_le hπ (r - 1 - (j : ℕ)) j ⟨r - 1, by omega⟩ (by simp only; omega)
  have h3 := (π ⟨r - 1, by omega⟩).isLt
  omega

/-- Отображение из доказательства достаточности в лемме 3.9:
`x ↦ x + a` при `x < j` и `x ↦ x + b` при `x ≥ j`. -/
def shiftMap (r n j a b : ℕ) (ha : ∀ x, x < r → x < j → x + a < n)
    (hb : ∀ x, x < r → x + b < n) : Fin r → Fin n :=
  fun x => if hx : (x : ℕ) < j then ⟨x + a, ha x x.isLt hx⟩ else ⟨x + b, hb x x.isLt⟩

lemma shiftMap_val (r n j a b : ℕ) (ha : ∀ x, x < r → x < j → x + a < n)
    (hb : ∀ x, x < r → x + b < n) (x : Fin r) :
    ((shiftMap r n j a b ha hb x : Fin n) : ℕ) = if (x : ℕ) < j then x + a else x + b := by
  unfold shiftMap
  split <;> rfl

lemma shiftMap_strictMono (r n j a b : ℕ) (ha : ∀ x, x < r → x < j → x + a < n)
    (hb : ∀ x, x < r → x + b < n) (hab : a ≤ b) : StrictMono (shiftMap r n j a b ha hb) := by
  intro x y hxy
  have hxy' : (x : ℕ) < y := hxy
  show ((shiftMap r n j a b ha hb x : Fin n) : ℕ) < (shiftMap r n j a b ha hb y : Fin n)
  rw [shiftMap_val, shiftMap_val]
  split_ifs <;> omega

/-- **Лемма 3.9 статьи.** Пусть `r ≤ n` и `k < l`. Тогда `(k,l) ∈ E(Inc_{r,n}(G_r))`
в том и только в том случае, если есть ребро `(i,j)` графа `G_r`, `i < j`, с
`0 ≤ k - i ≤ l - j ≤ n - r`. -/
theorem incImage_adj_iff {r n : ℕ} (hrn : r ≤ n) (Gr : SimpleGraph (Fin r))
    {k l : Fin n} (hkl : k < l) :
    (incImage Gr n).Adj k l ↔
      ∃ i j : Fin r, i < j ∧ Gr.Adj i j ∧ (i : ℕ) ≤ k ∧ (j : ℕ) ≤ l ∧
        (k : ℕ) - i ≤ (l : ℕ) - j ∧ (l : ℕ) - j ≤ n - r := by
  simp only [incImage, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨π, hπ, i, j, hadj, rfl, rfl⟩ | ⟨π, hπ, i, j, hadj, rfl, rfl⟩⟩
    · have hij : i < j := hπ.lt_iff_lt.mp hkl
      exact ⟨i, j, hij, hadj, shifts_of_strictMono hπ hij⟩
    · have hji : j < i := hπ.lt_iff_lt.mp hkl
      exact ⟨j, i, hji, hadj.symm, shifts_of_strictMono hπ hji⟩
  · rintro ⟨i, j, hij, hadj, h1, h2, h3, h4⟩
    have hij' : (i : ℕ) < j := hij
    have hkl' : (k : ℕ) < l := hkl
    have hl := l.isLt
    have hj := j.isLt
    refine ⟨ne_of_lt hkl, Or.inl ⟨shiftMap r n j ((k : ℕ) - i) ((l : ℕ) - j)
      (by intro x _ hx; omega) (by intro x hx; omega), shiftMap_strictMono _ _ _ _ _ _ _ h3,
      i, j, hadj, ?_, ?_⟩⟩
    · apply Fin.ext
      rw [shiftMap_val]
      simp only [hij', ite_true]
      omega
    · apply Fin.ext
      rw [shiftMap_val]
      simp only [lt_irrefl, ite_false]
      omega

/-! ## 6. Цепочка `W_r`, заданная генератором `E(G_r) = {(1,2), (1,r), (r-1,r)}` -/

/-- Генератор `G_r` цепочки `W_r`
(в индексации `Fin r`: рёбра `{0,1}`, `{0,r-1}`, `{r-2,r-1}`). -/
def wGen (r : ℕ) : SimpleGraph (Fin r) :=
  SimpleGraph.fromRel fun i j =>
    ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = r) ∨
      ((i : ℕ) + 2 = r ∧ (j : ℕ) + 1 = r)

lemma wGen_adj_of_lt {r : ℕ} {i j : Fin r} (hij : i < j) :
    (wGen r).Adj i j ↔
      ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = r) ∨
        ((i : ℕ) + 2 = r ∧ (j : ℕ) + 1 = r) := by
  have hij' : (i : ℕ) < j := hij
  have hj := j.isLt
  simp only [wGen, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · omega
  · intro h
    exact ⟨ne_of_lt hij, Or.inl h⟩

/-- Явное описание `W_{r,n}` совпадает с `Inc_{r,n}(G_r)` (применение леммы 3.9). -/
theorem wGraph_eq_incImage (r n : ℕ) (hr : 4 ≤ r) (hrn : r ≤ n) :
    wGraph r n = incImage (wGen r) n := by
  have key : ∀ k l : Fin n, k < l → ((wGraph r n).Adj k l ↔ (incImage (wGen r) n).Adj k l) := by
    intro k l hkl
    have hkl' : (k : ℕ) < l := hkl
    have hk := k.isLt
    have hl := l.isLt
    rw [incImage_adj_iff hrn _ hkl]
    simp only [wGraph]
    constructor
    · rintro ⟨-, h⟩
      rcases h with h | h | h
      · -- обе вершины в [1, n-r+2]: ребро (1,2) генератора
        refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
        · show (0 : ℕ) < 1
          omega
        · rw [wGen_adj_of_lt (by show (0 : ℕ) < 1; omega)]
          exact Or.inl ⟨rfl, rfl⟩
        · simp only
          omega
      · -- обе вершины в [r-1, n]: ребро (r-1,r) генератора
        refine ⟨⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩, ?_, ?_, ?_⟩
        · show r - 2 < r - 1
          omega
        · rw [wGen_adj_of_lt (by show r - 2 < r - 1; omega)]
          exact Or.inr (Or.inr ⟨by simp only; omega, by simp only; omega⟩)
        · simp only
          omega
      · -- расстояние ≥ r-1: ребро (1,r) генератора
        refine ⟨⟨0, by omega⟩, ⟨r - 1, by omega⟩, ?_, ?_, ?_⟩
        · show 0 < r - 1
          omega
        · rw [wGen_adj_of_lt (by show 0 < r - 1; omega)]
          exact Or.inr (Or.inl ⟨rfl, by simp only; omega⟩)
        · simp only
          omega
    · rintro ⟨i, j, hij, hadj, h1, h2, h3, h4⟩
      have hij' : (i : ℕ) < j := hij
      rw [wGen_adj_of_lt hij] at hadj
      refine ⟨ne_of_lt hkl, ?_⟩
      omega
  ext k l
  rcases lt_trichotomy k l with h | h | h
  · exact key k l h
  · subst h
    simp
  · rw [SimpleGraph.adj_comm, key l k h, SimpleGraph.adj_comm]

/-- **Предложение (d) миниобзора для цепочки, заданной генератором.**
Пусть `r ≥ 4` и `G_n = Inc_{r,n}(G_r)`, `E(G_r) = {(1,2), (1,r), (r-1,r)}`. Тогда
`α(G_n) ≥ 2` при `r ≤ n ≤ 3r - 7` и `α(G_n) = 1` при `n ≥ 3r - 6`. -/
theorem indepNum_incImage_wGen (r : ℕ) (hr : 4 ≤ r) :
    (∀ n, r ≤ n → n ≤ 3 * r - 7 → 2 ≤ (incImage (wGen r) n).indepNum) ∧
    (∀ n, 3 * r - 6 ≤ n → (incImage (wGen r) n).indepNum = 1) := by
  constructor
  · intro n h1 h2
    rw [← wGraph_eq_incImage r n hr h1]
    exact (indepNum_wGraph r hr).1 n h1 h2
  · intro n hn
    rw [← wGraph_eq_incImage r n hr (by omega)]
    exact (indepNum_wGraph r hr).2 n hn

/-! ## 7. Монотонность: вдоль Inc-инвариантной цепочки `α` не возрастает -/

/-- **Лемма о монотонности.** Если цепочка `G` Inc-инвариантна и в графе `G (n+1)`
есть хотя бы одно ребро, то `α(G_{n+1}) ≤ α(G_n)`.
Идея: наибольшее независимое множество `S` графа `G_{n+1}` не содержит некоторой
вершины `v`; отображение `σ : [n] → [n+1]`, пропускающее `v`, строго возрастает, и
прообраз `S` независим в `G_n`. -/
theorem indepNum_succ_le {G : GraphChain} (hG : IsIncInvariant G) (n : ℕ)
    (hE : ∃ a b, (G (n + 1)).Adj a b) :
    (G (n + 1)).indepNum ≤ (G n).indepNum := by
  classical
  obtain ⟨S, hS⟩ := (G (n + 1)).exists_isNIndepSet_indepNum
  -- есть вершина v вне S
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra hall
    have hall' : ∀ v, v ∈ S := fun v => by_contra fun h => hall ⟨v, h⟩
    obtain ⟨a, b, hab⟩ := hE
    exact hS.isIndepSet (hall' a) (hall' b) hab.ne hab
  -- прообраз S при σ = succAbove v
  let T : Finset (Fin n) := univ.filter fun x => v.succAbove x ∈ S
  have hTS : T.image v.succAbove = S := by
    ext y
    simp only [T, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      have hne : y ≠ v := fun h => hv (h ▸ hy)
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hne
      exact ⟨z, hz ▸ hy, hz⟩
  have hcard : T.card = S.card := by
    rw [← hTS, card_image_of_injective _ Fin.succAbove_right_injective]
  have hT : (G n).IsIndepSet (T : Set (Fin n)) := by
    intro x hx y hy _ hadj
    simp only [T, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    have hadj' := hG n (n + 1) v.succAbove (Fin.strictMono_succAbove v) x y hadj
    exact hS.isIndepSet hx hy hadj'.ne hadj'
  rw [← hS.card_eq, ← hcard]
  exact hT.card_le_indepNum


/-! ## 8. Цепочка `D_s`, заданная генератором `E(G_{s+1}) = {(1, s+1)}` -/

/-- Генератор цепочки `D_s`: граф на `[s+1]` с единственным ребром `(1, s+1)`
(в индексации `Fin (s+1)`: ребро `{0, s}`). -/
def edgeGen (s : ℕ) : SimpleGraph (Fin (s + 1)) :=
  SimpleGraph.fromRel fun i j => (i : ℕ) = 0 ∧ (j : ℕ) = s

/-- `D_{n,s} = Inc_{s+1,n}(G_{s+1})` при `n ≥ s + 1` (применение леммы 3.9). -/
theorem distGraph_eq_incImage (s n : ℕ) (hs : 1 ≤ s) (hn : s + 1 ≤ n) :
    distGraph s n = incImage (edgeGen s) n := by
  have key : ∀ k l : Fin n, k < l →
      ((distGraph s n).Adj k l ↔ (incImage (edgeGen s) n).Adj k l) := by
    intro k l hkl
    have hkl' : (k : ℕ) < l := hkl
    have hl := l.isLt
    rw [incImage_adj_iff hn _ hkl]
    simp only [distGraph]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨⟨0, by omega⟩, ⟨s, by omega⟩, ?_, ?_, ?_⟩
      · show 0 < s
        omega
      · have hne : (⟨0, by omega⟩ : Fin (s + 1)) ≠ ⟨s, by omega⟩ := by
          intro h0
          have := congrArg Fin.val h0
          simp only at this
          omega
        exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩
      · simp only
        omega
    · rintro ⟨i, j, hij, hadj, h1, h2, h3, h4⟩
      have hij' : (i : ℕ) < j := hij
      simp only [edgeGen, SimpleGraph.fromRel_adj] at hadj
      refine ⟨ne_of_lt hkl, ?_⟩
      omega
  ext k l
  rcases lt_trichotomy k l with h | h | h
  · exact key k l h
  · subst h
    simp
  · rw [SimpleGraph.adj_comm, key l k h, SimpleGraph.adj_comm]

/-- **Теорема о цепочке `D_s`, заданной генератором:** `α(Inc_{s+1,n}(G_{s+1})) = s`
при всех `n ≥ s + 1`, то есть `α` постоянна на всей области `n ≥ ind = s + 1`. -/
theorem indepNum_incImage_edgeGen (s n : ℕ) (hs : 1 ≤ s) (hn : s + 1 ≤ n) :
    (incImage (edgeGen s) n).indepNum = s := by
  rw [← distGraph_eq_incImage s n hs hn, indepNum_distGraph s n hs]
  omega

end IncChains
