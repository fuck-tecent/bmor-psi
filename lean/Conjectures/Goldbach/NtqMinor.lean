import Mathlib

theorem Conjectures.Goldbach.NtqMinor : (by
  classical
  exact
    let W := fun (t : ℕ) (u : ℝ) => (1-(t:ℝ))*u^2
    ∀ (f : ℕ → ℝ), f 0 = 1 → ∀ t : ℕ, W t (f t) ≤ if t = 0 then 1 else 0) := by
  dsimp only
  intro f hf t
  by_cases ht : t = 0
  · simp [ht, hf]
  · rw [if_neg ht]
    have h : 1 ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)
