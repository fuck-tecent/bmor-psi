import Mathlib

theorem Conjectures.Goldbach.NtqFlat : (by
  classical
  exact
    let W := fun (t : ℕ) (u : ℝ) => (1-(t:ℝ))*u^2
    ∀ (s : Finset ℕ) (t : ℕ → ℕ) (u v : ℕ → ℝ),
    let S := fun r : ℝ => ∑ i ∈ s, W (t i) (u i + r*v i)
    let B := ∑ i ∈ s, (1-(t i:ℝ))*u i*v i
    let C := ∑ i ∈ s, ((t i:ℝ)-1)*(v i)^2
    (∀ i ∈ s, t i = 0 → v i = 0) → C = 0 → ∀ r : ℝ, S r = S 0) := by
  classical
  dsimp only
  intro s t u v hv hc r
  have hn : ∀ i ∈ s, 0 ≤ ((t i : ℝ) - 1) * v i ^ 2 := by
    intro i hi
    by_cases h : t i = 0
    · simp [hv i hi h]
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)) (sq_nonneg _)
  apply Finset.sum_congr rfl
  intro i hi
  have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hc i hi
  rcases mul_eq_zero.mp he with h | h
  · simp [sub_eq_zero.mp h]
  · simp [sq_eq_zero_iff.mp h]
