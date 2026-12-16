/- Пробное утверждение: строго возрастающее отображение не уменьшает расстояний.
   Вершины 0, …, n-1 (тип `Fin n`) соответствуют вершинам 1, …, n статьи. -/
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace IncChains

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

#print axioms strictMono_add_le

end IncChains
