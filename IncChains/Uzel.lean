/- Узел L4: независимое множество графа D_{n,s} содержит не больше s вершин.
   Вершины 0, …, n-1 (тип `Fin n`) соответствуют вершинам 1, …, n статьи. -/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Order.Interval.Finset.Nat

open Finset

namespace IncChains

/-- Граф `D_{n,s}` на `[n]`: вершины `i ≠ j` смежны, если `|i - j| ≥ s`. -/
def distGraph (s n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (s ≤ (i : ℕ) - j ∨ s ≤ (j : ℕ) - i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Узел L4. Независимое множество графа `D_{n,s}` (`s ≥ 1`) содержит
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

#print axioms card_le_of_isIndepSet

end IncChains
