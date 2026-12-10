import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Weighted

/- 基于题库版本 34052352 的 SqrtPrincipalEndpoint，对集中选择权重新估计。 -/
open SqrtPrincipalEndpoint.Weighted MeasureTheory Set Filter
namespace ConcentratedBudget
private theorem integrableOn_G_mul {N : ℝ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : Measurable f)
    (hWeighted : IntegrableOn (fun u => (N * u + 1) ^ 6 * ‖f u‖) (Ioi 0)) :
    IntegrableOn (fun u => G (N * u) * f u) (Ioi 0) := by
  apply hWeighted.mono' (((G_measurable.comp (by fun_prop)).mul hf).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  change ‖G (N * u) * f u‖ ≤ (N * u + 1) ^ 6 * ‖f u‖
  rw [norm_mul, Real.norm_of_nonneg (G_nonneg _)]
  exact mul_le_mul_of_nonneg_right (G_le _ (mul_nonneg hN.le (mem_Ioi.mp hu).le)) (norm_nonneg _)

private theorem integrableOn_polynomial_mul_exp (P : Polynomial ℝ) :
    IntegrableOn (fun u : ℝ => P.eval u * Real.exp (84 * (1 - u))) (Ioi 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have h := hP.add hQ
    change IntegrableOn (fun u : ℝ => P.eval u * Real.exp (84 * (1 - u)) +
      Q.eval u * Real.exp (84 * (1 - u))) (Ioi 0) at h
    simpa only [Polynomial.eval_add, add_mul] using h
  | monomial n c =>
    have hs : (-1 : ℝ) < (n : ℝ) :=
      (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg n)
    have h : IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-(84 : ℝ) * u)) (Ioi 0) := by
      simpa only [Real.rpow_natCast, Real.rpow_one] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := 84)
          hs one_pos (by norm_num))
    have hfun : (fun u : ℝ => (Polynomial.monomial n c).eval u * Real.exp (84 * (1 - u))) =
        (fun u : ℝ => (c * Real.exp 84) * (u ^ n * Real.exp (-(84 : ℝ) * u))) := by
      funext u
      rw [Polynomial.eval_monomial, show 84 * (1 - u) = 84 + -(84 : ℝ) * u by ring,
        Real.exp_add]
      ring
    rw [hfun]
    exact h.const_mul _

private theorem integrableOn_weighted_envelope (N : ℝ) :
    IntegrableOn (fun u : ℝ =>
      (N * u + 1) ^ 6 * (Real.exp (84 * (1 - u)) * (64*u^63+88*u^64))) (Ioi 0) := by
  let P : Polynomial ℝ := (Polynomial.C N * Polynomial.X + 1) ^ 6 *
    (Polynomial.C 64 * Polynomial.X ^ 63 + Polynomial.C 88 * Polynomial.X^64)
  have hfun : (fun u : ℝ => P.eval u * Real.exp (84 * (1 - u))) =
      (fun u : ℝ =>
        (N * u + 1) ^ 6 * (Real.exp (84 * (1 - u)) * (64*u^63+88*u^64))) := by
    funext u
    simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    ring
  rw [← hfun]
  exact integrableOn_polynomial_mul_exp P

theorem integrableOn_weighted_deriv (N : ℝ) {w : ℝ → ℝ}
    (hc : Continuous (deriv w))
    (hBound : ∀ u : ℝ, 0 < u →
      |deriv w u| ≤ Real.exp (84 * (1 - u)) * (64*u^63+88*u^64)) :
    IntegrableOn (fun u => (N * u + 1) ^ 6 * |deriv w u|) (Ioi 0) := by
  have hMeas : Continuous (fun u : ℝ => (N * u + 1) ^ 6 * |deriv w u|) := by fun_prop
  apply (integrableOn_weighted_envelope N).mono' hMeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hBound u hu) (by positivity)


theorem integrableOn_G_mul_neg_deriv {N : ℝ} (hN : 0 < N) {w : ℝ → ℝ}
    (hc : Continuous (deriv w))
    (hBound : ∀ u : ℝ, 0 < u →
      |deriv w u| ≤ Real.exp (84 * (1 - u)) * (64*u^63+88*u^64)) :
    IntegrableOn (fun u => G (N * u) * (-deriv w u)) (Ioi 0) := by
  apply integrableOn_G_mul (f := fun u => -deriv w u) hN hc.neg.measurable
  simpa only [Real.norm_eq_abs, abs_neg] using integrableOn_weighted_deriv N hc hBound


end ConcentratedBudget
