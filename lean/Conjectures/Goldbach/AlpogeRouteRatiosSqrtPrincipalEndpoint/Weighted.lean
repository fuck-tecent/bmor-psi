import Mathlib

/- 依据题库 AlpogeRoutePrincipalAbelEffectiveError 的 Abel 求和证明，改用平方根权和六次可积上界。 -/
namespace SqrtPrincipalEndpoint.Weighted

open ArithmeticFunction Filter MeasureTheory Set
open scoped ArithmeticFunction BigOperators Topology

noncomputable def c (n : ℕ) : ℝ := Real.sqrt n * vonMangoldt n

private theorem c_nonneg (n : ℕ) : 0 ≤ c n := mul_nonneg (Real.sqrt_nonneg _) vonMangoldt_nonneg

noncomputable def G (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (⌊x⌋₊ + 1), ∑ j ∈ Finset.range (⌊x⌋₊ + 1),
    if (i : ℝ) + (j : ℝ) ≤ x then c i * c j else 0

noncomputable def coeffAt (x : ℝ) (p : ℕ × ℕ) : ℝ :=
  if (p.1 : ℝ) + (p.2 : ℝ) ≤ x then c p.1 * c p.2 else 0

private theorem coeffAt_nonneg (x : ℝ) (p : ℕ × ℕ) : 0 ≤ coeffAt x p := by
  unfold coeffAt
  split_ifs
  · exact mul_nonneg (c_nonneg _) (c_nonneg _)
  · exact le_rfl

private theorem hasSum_coeffAt (x : ℝ) : HasSum (coeffAt x) (G x) := by
  let s := Finset.range (⌊x⌋₊ + 1)
  have h : HasSum (coeffAt x) (∑ p ∈ s ×ˢ s, coeffAt x p) := by
    apply hasSum_sum_of_ne_finset_zero
    intro p hp
    unfold coeffAt
    apply ite_eq_right
    intro hpx
    apply hp
    rw [Finset.mem_product]
    constructor
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor ((le_add_of_nonneg_right (Nat.cast_nonneg p.2)).trans hpx)))
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor ((le_add_of_nonneg_left (Nat.cast_nonneg p.1)).trans hpx)))
  simpa only [Finset.sum_product, G, s, coeffAt] using h

theorem G_nonneg (x : ℝ) : 0 ≤ G x := by
  unfold G
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => coeffAt_nonneg x (i, j)

private theorem vonMangoldt_le_natCast (n : ℕ) : vonMangoldt n ≤ (n : ℝ) :=
  vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))

theorem G_le_floor (x : ℝ) : G x ≤ ((⌊x⌋₊ : ℝ) + 1) ^ 6 := by
  let m := ⌊x⌋₊ + 1
  have h (n : ℕ) (hn : n ∈ Finset.range m) : c n ≤ (m : ℝ)^2 := by
    have hn' : (n:ℝ) ≤ m := Nat.cast_le.mpr (Finset.mem_range.mp hn).le
    have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
    have hr : Real.sqrt n ≤ m := (Real.sqrt_le_iff).2 ⟨by positivity,by nlinarith⟩
    simpa [c,pow_two] using mul_le_mul hr ((vonMangoldt_le_natCast n).trans hn') vonMangoldt_nonneg (Nat.cast_nonneg _)
  calc
    G x ≤ ∑ _i ∈ Finset.range m, ∑ _j ∈ Finset.range m, (m : ℝ)^2 * (m : ℝ)^2 := by
      unfold G
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      split_ifs
      · exact mul_le_mul (h i hi) (h j hj) (c_nonneg _) (sq_nonneg _)
      · positivity
    _ = ((⌊x⌋₊ : ℝ) + 1) ^ 6 := by simp [m]; ring

theorem G_le (x : ℝ) (hx : 0 ≤ x) : G x ≤ (x + 1) ^ 6 :=
  (G_le_floor x).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add (Nat.floor_le hx) le_rfl) 6)

private theorem coeffAt_measurable (p : ℕ × ℕ) : Measurable (fun x => coeffAt x p) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem G_mono : Monotone G := by
  intro x y hxy
  rw [← (hasSum_coeffAt x).tsum_eq, ← (hasSum_coeffAt y).tsum_eq]
  refine (hasSum_coeffAt x).summable.tsum_le_tsum (fun p => ?_) (hasSum_coeffAt y).summable
  by_cases hp : (p.1 : ℝ) + (p.2 : ℝ) ≤ x
  · simp [coeffAt, hp, hp.trans hxy]
  · simpa only [coeffAt, ite_eq_right hp] using coeffAt_nonneg y p

theorem G_measurable : Measurable G := G_mono.measurable

private theorem integrableOn_G_mul {N : ℝ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : Measurable f)
    (hWeighted : IntegrableOn (fun u => (N * u + 1) ^ 6 * ‖f u‖) (Ioi 0)) :
    IntegrableOn (fun u => G (N * u) * f u) (Ioi 0) := by
  apply hWeighted.mono' (((G_measurable.comp (by fun_prop)).mul hf).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  change ‖G (N * u) * f u‖ ≤ (N * u + 1) ^ 6 * ‖f u‖
  rw [norm_mul, Real.norm_of_nonneg (G_nonneg _)]
  exact mul_le_mul_of_nonneg_right (G_le _ (mul_nonneg hN.le (mem_Ioi.mp hu).le)) (norm_nonneg _)

private theorem integral_coeffAt {N : ℝ} (hN : 0 < N) {w : ℝ → ℝ}
    (hd : Differentiable ℝ w) (hDecay : Tendsto w atTop (𝓝 0))
    (hD : IntegrableOn (deriv w) (Ioi 0)) (p : ℕ × ℕ) :
    (∫ u in Ioi (0 : ℝ), coeffAt (N * u) p * (-deriv w u)) =
      c p.1 * c p.2 * w (((p.1 : ℝ) + (p.2 : ℝ)) / N) := by
  let a : ℝ := ((p.1 : ℝ) + (p.2 : ℝ)) / N
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hfun : (fun u => coeffAt (N * u) p * (-deriv w u)) =
      (Ici a).indicator (fun u => (c p.1 * c p.2) * (-deriv w u)) := by
    funext u
    simp only [coeffAt, indicator_apply, Set.mem_Ici, a]
    simp only [div_le_iff₀ hN, mul_comm u N, ite_mul, zero_mul]
  have hrestrict :
      (volume.restrict (Ioi (0 : ℝ))).restrict (Ici a) = volume.restrict (Ioi a) := by
    rw [Measure.restrict_restrict measurableSet_Ici]
    apply Measure.restrict_congr_set
    filter_upwards [Ioi_ae_eq_Ici (μ := volume) (a := a)] with u hu
    constructor
    · intro h
      exact hu.mpr h.1
    · intro h
      exact ⟨hu.mp h, ha.trans_lt h⟩
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := a) (fun u _ => (hd u).hasDerivAt) (hD.mono_set (fun _ hu => ha.trans_lt hu)) hDecay
  rw [hfun, integral_indicator measurableSet_Ici, hrestrict, integral_const_mul,
    integral_neg, hint, zero_sub, neg_neg]


theorem hasSum_weighted_of_integrable {N : ℝ} (hN : 0 < N) {w : ℝ → ℝ}
    (hd : Differentiable ℝ w) (hc : Continuous (deriv w))
    (hDecay : Tendsto w atTop (𝓝 0))
    (hWeighted : IntegrableOn (fun u => (N * u + 1) ^ 6 * |deriv w u|) (Ioi 0)) :
    HasSum (fun p : ℕ × ℕ =>
      c p.1 * c p.2 * w (((p.1 : ℝ) + (p.2 : ℝ)) / N))
      (∫ u in Ioi (0 : ℝ), G (N * u) * (-deriv w u)) := by
  have hD : IntegrableOn (deriv w) (Ioi 0) := by
    apply hWeighted.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    rw [Real.norm_eq_abs]
    have hbase : (1 : ℝ) ≤ N * u + 1 := by
      linarith [mul_nonneg hN.le (mem_Ioi.mp hu).le]
    have hpow : (1 : ℝ) ≤ (N * u + 1) ^ 6 := by
      simpa using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hbase 6
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (abs_nonneg (deriv w u))
  have hG : IntegrableOn (fun u => G (N * u) * |deriv w u|) (Ioi 0) := by
    apply integrableOn_G_mul hN hc.abs.measurable
    simpa only [Real.norm_eq_abs, abs_abs] using hWeighted
  have hseries : HasSum (fun p : ℕ × ℕ =>
      ∫ u in Ioi (0 : ℝ), coeffAt (N * u) p * (-deriv w u))
      (∫ u in Ioi (0 : ℝ), G (N * u) * (-deriv w u)) := by
    refine hasSum_integral_of_dominated_convergence
      (fun p u => coeffAt (N * u) p * |deriv w u|) ?_ ?_ ?_ ?_ ?_
    · intro p
      exact (((coeffAt_measurable p).comp (by fun_prop)).mul
        hc.neg.measurable).aestronglyMeasurable
    · intro p
      exact Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (coeffAt_nonneg _ _)]
    · exact Eventually.of_forall fun u => ((hasSum_coeffAt (N * u)).mul_right |deriv w u|).summable
    · have hfun : (fun u : ℝ => ∑' p : ℕ × ℕ, coeffAt (N * u) p * |deriv w u|) =
          (fun u => G (N * u) * |deriv w u|) :=
        funext fun u => ((hasSum_coeffAt (N * u)).mul_right |deriv w u|).tsum_eq
      rw [hfun]
      exact hG
    · exact Eventually.of_forall fun u => (hasSum_coeffAt (N * u)).mul_right (-deriv w u)
  simpa only [integral_coeffAt hN hd hDecay hD] using hseries

private theorem integrableOn_polynomial_mul_exp (P : Polynomial ℝ) :
    IntegrableOn (fun u : ℝ => P.eval u * Real.exp (20 * (1 - u))) (Ioi 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have h := hP.add hQ
    change IntegrableOn (fun u : ℝ => P.eval u * Real.exp (20 * (1 - u)) +
      Q.eval u * Real.exp (20 * (1 - u))) (Ioi 0) at h
    simpa only [Polynomial.eval_add, add_mul] using h
  | monomial n c =>
    have hs : (-1 : ℝ) < (n : ℝ) :=
      (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg n)
    have h : IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-(20 : ℝ) * u)) (Ioi 0) := by
      simpa only [Real.rpow_natCast, Real.rpow_one] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := 20)
          hs one_pos (by norm_num))
    have hfun : (fun u : ℝ => (Polynomial.monomial n c).eval u * Real.exp (20 * (1 - u))) =
        (fun u : ℝ => (c * Real.exp 20) * (u ^ n * Real.exp (-(20 : ℝ) * u))) := by
      funext u
      rw [Polynomial.eval_monomial, show 20 * (1 - u) = 20 + -(20 : ℝ) * u by ring,
        Real.exp_add]
      ring
    rw [hfun]
    exact h.const_mul _

private theorem integrableOn_weighted_envelope (N : ℝ) :
    IntegrableOn (fun u : ℝ =>
      (N * u + 1) ^ 6 * (Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u))) (Ioi 0) := by
  let P : Polynomial ℝ := (Polynomial.C N * Polynomial.X + 1) ^ 6 *
    (Polynomial.C 80 * Polynomial.X ^ 2 + Polynomial.C (2 * Real.pi) * Polynomial.X)
  have hfun : (fun u : ℝ => P.eval u * Real.exp (20 * (1 - u))) =
      (fun u : ℝ =>
        (N * u + 1) ^ 6 * (Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u))) := by
    funext u
    simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    ring
  rw [← hfun]
  exact integrableOn_polynomial_mul_exp P

private theorem integrableOn_weighted_deriv (N : ℝ) {w : ℝ → ℝ}
    (hc : Continuous (deriv w))
    (hBound : ∀ u : ℝ, 0 < u →
      |deriv w u| ≤ Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u)) :
    IntegrableOn (fun u => (N * u + 1) ^ 6 * |deriv w u|) (Ioi 0) := by
  have hMeas : Continuous (fun u : ℝ => (N * u + 1) ^ 6 * |deriv w u|) := by fun_prop
  apply (integrableOn_weighted_envelope N).mono' hMeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hBound u hu) (by positivity)


theorem integrableOn_G_mul_neg_deriv {N : ℝ} (hN : 0 < N) {w : ℝ → ℝ}
    (hc : Continuous (deriv w))
    (hBound : ∀ u : ℝ, 0 < u →
      |deriv w u| ≤ Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u)) :
    IntegrableOn (fun u => G (N * u) * (-deriv w u)) (Ioi 0) := by
  apply integrableOn_G_mul (f := fun u => -deriv w u) hN hc.neg.measurable
  simpa only [Real.norm_eq_abs, abs_neg] using integrableOn_weighted_deriv N hc hBound


theorem hasSum_weighted {N : ℝ} (hN : 0 < N) {w : ℝ → ℝ}
    (hd : Differentiable ℝ w) (hc : Continuous (deriv w))
    (hDecay : Tendsto w atTop (𝓝 0))
    (hBound : ∀ u : ℝ, 0 < u →
      |deriv w u| ≤ Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u)) :
    HasSum (fun p : ℕ × ℕ =>
      c p.1 * c p.2 * w (((p.1 : ℝ) + (p.2 : ℝ)) / N))
      (∫ u in Ioi (0 : ℝ), G (N * u) * (-deriv w u)) :=
  hasSum_weighted_of_integrable hN hd hc hDecay (integrableOn_weighted_deriv N hc hBound)

end SqrtPrincipalEndpoint.Weighted
