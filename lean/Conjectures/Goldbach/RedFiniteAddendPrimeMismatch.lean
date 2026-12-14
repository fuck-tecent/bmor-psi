import Mathlib
import Main
import Conjectures.Goldbach.RedFiniteAddendPrimeMismatch.Finish

theorem Conjectures.Goldbach.RedFiniteAddendPrimeMismatch : (by
  classical
  exact
    ∀ A : Finset ℕ, 2 ≤ A.card → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ B : Set ℕ,
      let sumset := fun n : ℕ => ∃ a ∈ A, ∃ b ∈ B, a+b=n
      c * (X : ℝ) ≤ Real.log X *
        (((Finset.Icc 1 X).filter fun n => ¬ (sumset n ↔ Nat.Prime n)).card : ℝ)) := by
  exact RedAdd.mismatch LFunction_eq_zero_re


