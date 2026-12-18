import Mathlib

theorem Conjectures.EhMomentFrontier.EhPrincipalShellFromEnergy : (by
  classical
  exact ∀ {x : ℝ} {N : ℕ} (C : ℝ) (E : ℕ → ℝ),
    1 ≤ x → 1 ≤ Real.log x → 1 ≤ C →
    (∀ q ∈ Finset.Ioc (N / 2) N,
      0 ≤ E q ∧ E q ≤ C * x * Real.log x ^ 4) →
    (∑ q ∈ Finset.Ioc (N / 2) N, 1 / (q.totient : ℝ) ≤ 6 * Real.log x) →
    (∑ q ∈ Finset.Ioc (N / 2) N, E q ^ 2 / (q.totient : ℝ)) ≤
      16 * C ^ 4 * x ^ 2 * Real.log x ^ 9) := by
  intro x N C E hx hl hc hE hs
  have hC : 0 ≤ C := by linarith
  have hL : 0 ≤ Real.log x := by linarith
  calc
    _ ≤ ∑ q ∈ Finset.Ioc (N / 2) N,
        (C * x * Real.log x ^ 4)^2 * (1 / (q.totient : ℝ)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (hE q hq).1 (hE q hq).2 2) (Nat.cast_nonneg _)
    _ ≤ (C * x * Real.log x ^ 4)^2 * (6 * Real.log x) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = 6 * C^2 * (x^2 * Real.log x^9) := by ring
    _ ≤ 16 * C^4 * (x^2 * Real.log x^9) := by
      have hp : C^2 ≤ C^4 := pow_le_pow_right₀ hc (by decide)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [sq_nonneg C]
    _ = _ := by ring

