import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

theorem Conjectures.Goldbach.ExploreVanDerCorputSecondDerivativeMinimaxSqrt : (letI := Classical.propDecidable;
∀ (N lam : ℝ), 1 ≤ N → 0 < lam →
  (2 * Real.sqrt N ≤ N * Real.sqrt lam + 1 / Real.sqrt lam) ∧
  (N * Real.sqrt lam + 1 / Real.sqrt lam = 2 * Real.sqrt N ↔ lam = 1 / N)) := by
  intro N lam hN hlam
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hNnonneg : 0 ≤ N := le_of_lt hNpos
  have hLnonneg : 0 ≤ lam := le_of_lt hlam
  have hx : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hy : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hx2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNnonneg
  have hy2 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hLnonneg
  have hdiv : (1 / Real.sqrt lam) * Real.sqrt lam = 1 := by
    field_simp
  have hscaled : N * Real.sqrt lam ^ 2 = (Real.sqrt N * Real.sqrt lam) ^ 2 := by
    rw [mul_pow, hx2]
  have hproduct_sq : (Real.sqrt N * Real.sqrt lam) ^ 2 = N * lam := by
    rw [mul_pow, hx2, hy2]
  have hsq : 0 ≤ (Real.sqrt N * Real.sqrt lam - 1) ^ 2 := sq_nonneg _
  constructor
  · apply (mul_le_mul_iff_right₀ hy).mp
    nlinarith
  · constructor
    · intro heq
      have heqmul := congrArg (fun t : ℝ => t * Real.sqrt lam) heq
      have hzero : (Real.sqrt N * Real.sqrt lam - 1) ^ 2 = 0 := by
        nlinarith
      have hprod : Real.sqrt N * Real.sqrt lam = 1 := by
        nlinarith [sq_nonneg (Real.sqrt N * Real.sqrt lam - 1)]
      have hNlam : N * lam = 1 := by
        nlinarith [sq_nonneg (Real.sqrt N * Real.sqrt lam + 1)]
      apply (eq_div_iff (ne_of_gt hNpos)).2
      nlinarith
    · intro heq
      have hNlam : N * lam = 1 := by
        rw [heq]
        field_simp
      have hprod2 : (Real.sqrt N * Real.sqrt lam) ^ 2 = 1 := by
        calc
          (Real.sqrt N * Real.sqrt lam) ^ 2 = Real.sqrt N ^ 2 * Real.sqrt lam ^ 2 := mul_pow _ _ _
          _ = 1 := by rw [hx2, hy2, hNlam]
      have hprodpos : 0 < Real.sqrt N * Real.sqrt lam := mul_pos hx hy
      have hprod : Real.sqrt N * Real.sqrt lam = 1 := by nlinarith
      apply (mul_right_cancel₀ (ne_of_gt hy))
      nlinarith
