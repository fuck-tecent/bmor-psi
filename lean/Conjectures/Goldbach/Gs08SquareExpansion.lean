import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem Conjectures.Goldbach.Gs08SquareExpansion : (by
  classical
  exact
    ∀ S : Finset ℕ, ∀ f : ℕ → ℝ, (∀ i ∈ S, f i = 0 ∨ f i = 1) → (∑ i ∈ S, f i)^2 = (∑ i ∈ S, f i) + ∑ i ∈ S, ∑ j ∈ S.erase i, f i*f j) := by
  classical
  intro S f hf
  rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mul_sum, ← Finset.add_sum_erase S (fun j => f i * f j) hi]
  congr 1
  rcases hf i hi with e | e <;> simp [e]
