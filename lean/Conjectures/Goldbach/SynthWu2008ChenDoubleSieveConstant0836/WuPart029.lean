import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart023
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart024
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart025

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4QuadraticConvolutionContinuation

open Complex Finset Filter MeasureTheory Set Asymptotics

open scoped Topology

namespace AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

open DirichletCharacter

variable {q : ℕ} [NeZero q]

noncomputable def quadraticConvolutionError (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  quadraticSiegelConvolutionSummatory χ ⌊t⌋₊ - t * (χ.LFunction 1).re

noncomputable def quadraticConvolutionErrorKernel
    (χ : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  (quadraticConvolutionError χ t : ℂ) * (t : ℂ) ^ (-(s + 1))

noncomputable def quadraticConvolutionErrorIntegral
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), quadraticConvolutionErrorKernel χ s t

noncomputable def quadraticConvolutionCutoffError
    (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator fun t => (quadraticConvolutionError χ t : ℂ)

theorem measurable_quadraticConvolutionError (χ : DirichletCharacter ℂ q) :
    Measurable (quadraticConvolutionError χ) := by
  exact ((StronglyMeasurable.of_discrete (f := quadraticSiegelConvolutionSummatory χ)).measurable.comp
    measurable_id.nat_floor).sub (measurable_id.mul_const _)

theorem measurable_quadraticConvolutionCutoffError (χ : DirichletCharacter ℂ q) :
    Measurable (quadraticConvolutionCutoffError χ) :=
  (Complex.measurable_ofReal.comp (measurable_quadraticConvolutionError χ)).indicator
    measurableSet_Ioi

theorem IsPrimitive.abs_quadraticConvolutionError_le
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {t : ℝ} (ht : 1 ≤ t) :
    |quadraticConvolutionError χ t| ≤ 81 * q * Real.sqrt t :=
  IsPrimitive.abs_quadratic_convolution_floor_sub_LValue_main_le χ hprim hχ ht

theorem IsPrimitive.norm_quadraticConvolutionCutoffError_le
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (t : ℝ) :
    ‖quadraticConvolutionCutoffError χ t‖ ≤ 81 * q * Real.sqrt t := by
  by_cases ht : 1 < t
  · simpa [quadraticConvolutionCutoffError, ht] using
      IsPrimitive.abs_quadraticConvolutionError_le χ hprim hχ ht.le
  · simp [quadraticConvolutionCutoffError, ht]
    positivity

theorem IsPrimitive.locallyIntegrable_quadraticConvolutionCutoffError
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    LocallyIntegrable (quadraticConvolutionCutoffError χ) := by
  refine (show Continuous (fun t : ℝ => 81 * (q : ℝ) * Real.sqrt t) by
    fun_prop).locallyIntegrable.mono
      (measurable_quadraticConvolutionCutoffError χ).aestronglyMeasurable ?_
  filter_upwards [] with t
  exact (IsPrimitive.norm_quadraticConvolutionCutoffError_le χ hprim hχ t).trans
    (Real.le_norm_self _)

theorem IsPrimitive.quadraticConvolutionCutoffError_isBigO_atTop
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    quadraticConvolutionCutoffError χ =O[atTop] (fun t : ℝ => t ^ (1 / 2 : ℝ)) := by
  refine isBigO_iff.mpr ⟨81 * q, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
    using IsPrimitive.norm_quadraticConvolutionCutoffError_le χ hprim hχ t

theorem quadraticConvolutionCutoffError_isBigO_zero
    (χ : DirichletCharacter ℂ q) (b : ℝ) :
    quadraticConvolutionCutoffError χ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ b) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds)] with t ht
  simp [quadraticConvolutionCutoffError, not_lt.mpr ht.le]

private theorem wu41_cutoff_mellin_kernel (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (fun t : ℝ => (t : ℂ) ^ (-s - 1) • quadraticConvolutionCutoffError χ t) =
      (Ioi (1 : ℝ)).indicator (quadraticConvolutionErrorKernel χ s) := by
  funext t
  by_cases ht : 1 < t
  · simp [quadraticConvolutionCutoffError, quadraticConvolutionErrorKernel, ht,
      smul_eq_mul, sub_eq_add_neg, mul_comm, add_comm]
  · simp [quadraticConvolutionCutoffError, ht]

theorem mellin_quadraticConvolutionCutoffError
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (quadraticConvolutionCutoffError χ) (-s) =
      quadraticConvolutionErrorIntegral χ s := by
  rw [mellin, wu41_cutoff_mellin_kernel, setIntegral_indicator measurableSet_Ioi]
  simp only [Ioi_inter_Ioi, max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]
  rfl

theorem IsPrimitive.mellinConvergent_quadraticConvolutionCutoffError
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    MellinConvergent (quadraticConvolutionCutoffError χ) (-s) := by
  apply mellinConvergent_of_isBigO_rpow
    ((IsPrimitive.locallyIntegrable_quadraticConvolutionCutoffError χ hprim hχ).locallyIntegrableOn _)
    (a := -(1 / 2)) (b := -s.re - 1)
  · simpa using IsPrimitive.quadraticConvolutionCutoffError_isBigO_atTop χ hprim hχ
  · simp only [neg_re]; linarith
  · exact quadraticConvolutionCutoffError_isBigO_zero χ _
  · simp only [neg_re]; linarith

theorem IsPrimitive.integrableOn_quadraticConvolutionErrorKernel
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (quadraticConvolutionErrorKernel χ s) (Ioi (1 : ℝ)) := by
  have h := IsPrimitive.mellinConvergent_quadraticConvolutionCutoffError χ hprim hχ hs
  rw [MellinConvergent, wu41_cutoff_mellin_kernel,
    integrableOn_indicator_iff
      (show NullMeasurableSet (Ioi (1 : ℝ)) volume from measurableSet_Ioi.nullMeasurableSet)] at h
  simpa only [Ioi_inter_Ioi, max_eq_left (show (0 : ℝ) ≤ 1 by norm_num)] using h

theorem IsPrimitive.differentiableAt_quadraticConvolutionErrorIntegral
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (quadraticConvolutionErrorIntegral χ) s := by
  have hm : DifferentiableAt ℂ (mellin (quadraticConvolutionCutoffError χ)) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      ((IsPrimitive.locallyIntegrable_quadraticConvolutionCutoffError χ hprim hχ).locallyIntegrableOn _)
      (a := -(1 / 2)) (b := -s.re - 1)
    · simpa using IsPrimitive.quadraticConvolutionCutoffError_isBigO_atTop χ hprim hχ
    · simp only [neg_re]; linarith
    · exact quadraticConvolutionCutoffError_isBigO_zero χ _
    · simp only [neg_re]; linarith
  simpa only [Function.comp_def, mellin_quadraticConvolutionCutoffError] using
    hm.comp s differentiableAt_id.neg

omit [NeZero q] in

theorem quadraticSiegelConvolution_ofReal_eq_zetaMul
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (n : ℕ) :
    (quadraticSiegelConvolution χ n : ℂ) = χ.zetaMul n := by
  apply Complex.ext
  · rfl
  · exact (zetaMul_im_eq_zero_of_sq_eq_one χ hquad n).symm

omit [NeZero q] in

theorem quadraticSiegelConvolutionSummatory_ofReal_eq_sum_zetaMul
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (n : ℕ) :
    (quadraticSiegelConvolutionSummatory χ n : ℂ) =
      ∑ k ∈ Finset.Icc 1 n, χ.zetaMul k := by
  simp only [quadraticSiegelConvolutionSummatory, ofReal_sum,
    quadraticSiegelConvolution_ofReal_eq_zetaMul χ hquad]

theorem IsPrimitive.quadraticSiegelConvolutionSummatory_isBigO
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    quadraticSiegelConvolutionSummatory χ =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨79 * q + |(χ.LFunction 1).re|, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr hnR)
  simp only [Real.norm_eq_abs, Real.rpow_one,
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  calc
    _ ≤ |quadraticSiegelConvolutionSummatory χ n - (n : ℝ) * (χ.LFunction 1).re| +
        (n : ℝ) * |(χ.LFunction 1).re| := by
      simpa only [sub_add_cancel, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using
        abs_add_le
          (quadraticSiegelConvolutionSummatory χ n - (n : ℝ) * (χ.LFunction 1).re)
          ((n : ℝ) * (χ.LFunction 1).re)
    _ ≤ 79 * q * Real.sqrt n + (n : ℝ) * |(χ.LFunction 1).re| := by
      exact add_le_add
        (IsPrimitive.abs_quadratic_convolution_sub_LValue_main_le χ hprim hχ n) le_rfl
    _ ≤ 79 * q * n + (n : ℝ) * |(χ.LFunction 1).re| := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ 79 * q by positivity)) le_rfl
    _ = _ := by ring

theorem IsPrimitive.sum_zetaMul_isBigO
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hquad : χ ^ 2 = 1) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ.zetaMul k) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  have h := IsPrimitive.quadraticSiegelConvolutionSummatory_isBigO χ hprim hχ
  rw [isBigO_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨C, hC.mono fun n hn => ?_⟩
  simpa only [← quadraticSiegelConvolutionSummatory_ofReal_eq_sum_zetaMul χ hquad,
    Complex.norm_real] using hn

private theorem wu41_mul_error_cpow (t : ℝ) (ht : 0 < t) (s : ℂ) :
    (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
  calc
    _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [cpow_one]
    _ = (t : ℂ) ^ ((1 : ℂ) + -(s + 1)) :=
      (cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')).symm
    _ = _ := by congr 1; ring

private theorem wu41_summatory_kernel_split
    (χ : DirichletCharacter ℂ q) (s : ℂ) {t : ℝ} (ht : 1 < t) :
    (quadraticSiegelConvolutionSummatory χ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      quadraticConvolutionErrorKernel χ s t +
        ((χ.LFunction 1).re : ℂ) * (t : ℂ) ^ (-s) := by
  rw [quadraticConvolutionErrorKernel, quadraticConvolutionError, ofReal_sub, ofReal_mul,
    sub_mul, ← wu41_mul_error_cpow t (by linarith) s]
  ring

theorem IsPrimitive.riemannZeta_mul_LFunction_eq_errorIntegral_of_one_lt_re
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hquad : χ ^ 2 = 1) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * χ.LFunction s =
      ((χ.LFunction 1).re : ℂ) * s / (s - 1) +
        s * quadraticConvolutionErrorIntegral χ s := by
  have hid := LSeries_eq_mul_integral (fun n => χ.zetaMul n)
    (r := 1) (by norm_num) hs (χ.LSeriesSummable_zetaMul hs)
    (IsPrimitive.sum_zetaMul_isBigO χ hprim hχ hquad)
  rw [← riemannZeta_mul_LFunction_eq_LSeries_zetaMul χ hs] at hid
  simp only [← quadraticSiegelConvolutionSummatory_ofReal_eq_sum_zetaMul χ hquad] at hid
  have hsplit :
      (∫ t in Ioi (1 : ℝ),
        (quadraticSiegelConvolutionSummatory χ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) =
        quadraticConvolutionErrorIntegral χ s +
          ((χ.LFunction 1).re : ℂ) * (-(1 : ℂ) / (-s + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => wu41_summatory_kernel_split χ s ht)]
    rw [integral_add
      (IsPrimitive.integrableOn_quadraticConvolutionErrorKernel χ hprim hχ (by linarith))
      ((integrableOn_Ioi_cpow_of_lt (by simpa using (neg_lt_neg hs))
        (by norm_num : (0 : ℝ) < 1)).const_mul ((χ.LFunction 1).re : ℂ)),
      integral_const_mul, integral_Ioi_cpow_of_lt (by simpa using (neg_lt_neg hs))
        (by norm_num : (0 : ℝ) < 1)]
    simp only [ofReal_one, one_cpow]
    rfl
  rw [hid, hsplit]
  have hm : -s + 1 = -(s - 1) := by ring
  rw [hm, div_neg, neg_div, neg_neg]
  ring

theorem IsPrimitive.riemannZeta₁_mul_LFunction_eq_errorIntegral
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hquad : χ ^ 2 = 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta₁ s * χ.LFunction s =
      ((χ.LFunction 1).re : ℂ) * s +
        (s - 1) * s * quadraticConvolutionErrorIntegral χ s := by
  let U : Set ℂ := {z | 1 / 2 < z.re}
  let F : ℂ → ℂ := fun z => ((χ.LFunction 1).re : ℂ) * z +
    (z - 1) * z * quadraticConvolutionErrorIntegral χ z
  let G : ℂ → ℂ := fun z => riemannZeta₁ z * χ.LFunction z
  have hUopen : IsOpen U := isOpen_re_gt (1 / 2)
  have hFdiff : DifferentiableOn ℂ F U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hE := IsPrimitive.differentiableAt_quadraticConvolutionErrorIntegral χ hprim hχ hz
    dsimp [F]
    fun_prop
  have hF : AnalyticOnNhd ℂ F U := hFdiff.analyticOnNhd hUopen
  have hG : AnalyticOnNhd ℂ G U :=
    (differentiable_riemannZeta₁.mul (χ.differentiable_LFunction hχ)).differentiableOn.analyticOnNhd
      isOpen_univ |>.mono (subset_univ U)
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have htwo : (2 : ℂ) ∈ U := by norm_num [U]
  have hevent : G =ᶠ[𝓝 (2 : ℂ)] F := by
    have htwo_re : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by norm_num
    filter_upwards [(isOpen_re_gt 1).mem_nhds htwo_re] with z hz
    change 1 < z.re at hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      norm_num at hz
    have hzeta : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz1),
        one_mul]
    dsimp [F, G]
    rw [hzeta, mul_assoc,
      IsPrimitive.riemannZeta_mul_LFunction_eq_errorIntegral_of_one_lt_re χ hprim hχ hquad hz]
    field_simp
  exact hG.eqOn_of_preconnected_of_eventuallyEq hF hpre htwo hevent hs

theorem IsPrimitive.riemannZeta_mul_LFunction_eq_errorIntegral
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hquad : χ ^ 2 = 1) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * χ.LFunction s =
      ((χ.LFunction 1).re : ℂ) * s / (s - 1) +
        s * quadraticConvolutionErrorIntegral χ s := by
  rw [riemannZeta_eq_inv_sub_mul hs1, mul_assoc,
    IsPrimitive.riemannZeta₁_mul_LFunction_eq_errorIntegral χ hprim hχ hquad hs]
  field_simp

end AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4QuadraticConvolutionWeightedSum

open Complex Finset Filter MeasureTheory

open scoped Topology

namespace AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

open DirichletCharacter

variable {q : ℕ} [NeZero q]

noncomputable def quadraticConvolutionWeightedSum
    (χ : DirichletCharacter ℂ q) (β x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, quadraticSiegelConvolution χ n * (n : ℝ) ^ (-β)

omit [NeZero q] in

private theorem wu42_convolution_sum_from_zero (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ n ∈ Icc 0 N, quadraticSiegelConvolution χ n =
      quadraticSiegelConvolutionSummatory χ N := by
  rw [← insert_Icc_add_one_left_eq_Icc (Nat.zero_le N), sum_insert (by simp)]
  simp [quadraticSiegelConvolution, quadraticSiegelConvolutionSummatory]

private theorem wu42_rpow_continuousOn (β x : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ β) (Set.Icc 1 x) := by
  intro t ht
  exact (Real.continuousAt_rpow_const _ _
    (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)))).continuousWithinAt

omit [NeZero q] in

theorem quadraticConvolutionWeightedSum_eq_abel
    (χ : DirichletCharacter ℂ q) (β x : ℝ) :
    quadraticConvolutionWeightedSum χ β x =
      x ^ (-β) * quadraticSiegelConvolutionSummatory χ ⌊x⌋₊ +
        β * ∫ t in Set.Ioc (1 : ℝ) x,
          quadraticSiegelConvolutionSummatory χ ⌊t⌋₊ * t ^ (-β - 1) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc 1 x) :
      HasDerivAt (fun t : ℝ => t ^ (-β)) (-β * t ^ (-β - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)))
  have hint : IntegrableOn (deriv (fun t : ℝ => t ^ (-β))) (Set.Icc 1 x) :=
    (((wu42_rpow_continuousOn (-β - 1) x).const_mul (-β)).integrableOn_Icc).congr_fun
      (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have h := sum_mul_eq_sub_integral_mul₀ (quadraticSiegelConvolution χ)
    (by simp [quadraticSiegelConvolution]) x (fun t ht => (hd t ht).differentiableAt) hint
  have hs :
      (∑ n ∈ Icc 0 ⌊x⌋₊, (n : ℝ) ^ (-β) * quadraticSiegelConvolution χ n) =
        quadraticConvolutionWeightedSum χ β x := by
    rw [← insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊),
      sum_insert (by simp)]
    simp [quadraticSiegelConvolution, quadraticConvolutionWeightedSum, mul_comm]
  rw [hs, wu42_convolution_sum_from_zero] at h
  have hi :
      (∫ t in Set.Ioc (1 : ℝ) x,
        deriv (fun t : ℝ => t ^ (-β)) t *
          ∑ n ∈ Icc 0 ⌊t⌋₊, quadraticSiegelConvolution χ n) =
      -β * ∫ t in Set.Ioc (1 : ℝ) x,
        quadraticSiegelConvolutionSummatory χ ⌊t⌋₊ * t ^ (-β - 1) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le, ht.2⟩).deriv, wu42_convolution_sum_from_zero]
    ring
  rw [hi] at h
  linarith

theorem quadraticConvolutionErrorKernel_ofReal
    (χ : DirichletCharacter ℂ q) (β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    quadraticConvolutionErrorKernel χ (β : ℂ) t =
      ((quadraticConvolutionError χ t * t ^ (-β - 1) : ℝ) : ℂ) := by
  rw [quadraticConvolutionErrorKernel, ofReal_mul, Complex.ofReal_cpow ht]
  congr 2
  push_cast
  ring

theorem IsPrimitive.integrableOn_real_quadraticConvolutionErrorKernel
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {β : ℝ} (hβ : 1 / 2 < β) :
    IntegrableOn (fun t : ℝ => quadraticConvolutionError χ t * t ^ (-β - 1))
      (Set.Ioi (1 : ℝ)) := by
  have h := (IsPrimitive.integrableOn_quadraticConvolutionErrorKernel χ hprim hχ
    (s := (β : ℂ)) hβ).re
  exact IntegrableOn.congr_fun h (fun t ht => by
    rw [quadraticConvolutionErrorKernel_ofReal χ β (le_of_lt (lt_trans zero_lt_one ht))]
    rfl) measurableSet_Ioi

theorem IsPrimitive.re_riemannZeta_mul_LFunction_eq_real_errorIntegral
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hquad : χ ^ 2 = 1) {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β ≠ 1) :
    (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ)).re =
      (χ.LFunction 1).re * β / (β - 1) +
        β * ∫ t in Set.Ioi (1 : ℝ),
          quadraticConvolutionError χ t * t ^ (-β - 1) := by
  have h := IsPrimitive.riemannZeta_mul_LFunction_eq_errorIntegral χ hprim hχ hquad
    (s := (β : ℂ)) hβ (by exact_mod_cast hβ1)
  have hI :
      (quadraticConvolutionErrorIntegral χ (β : ℂ)).re =
        ∫ t in Set.Ioi (1 : ℝ),
          quadraticConvolutionError χ t * t ^ (-β - 1) := by
    calc
      _ = ∫ t in Set.Ioi (1 : ℝ),
          (quadraticConvolutionErrorKernel χ (β : ℂ) t).re :=
        (integral_re (IsPrimitive.integrableOn_quadraticConvolutionErrorKernel
          χ hprim hχ (s := (β : ℂ)) hβ)).symm
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [quadraticConvolutionErrorKernel_ofReal χ β
          (le_of_lt (lt_trans zero_lt_one ht))]
        rfl
  have hmain :
      ((χ.LFunction 1).re : ℂ) * (β : ℂ) / ((β : ℂ) - 1) =
        (((χ.LFunction 1).re * β / (β - 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [h, add_re, hmain, ofReal_re, re_ofReal_mul, hI]

private theorem wu42_sqrt_mul_weight {t : ℝ} (ht : 0 < t) (β : ℝ) :
    Real.sqrt t * t ^ (-β - 1) = t ^ (-β - 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
  congr 1
  ring

theorem IsPrimitive.abs_quadraticConvolutionError_tail_le
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {β x : ℝ} (hβ : 1 / 2 < β) (hx : 1 ≤ x) :
    |∫ t in Set.Ioi x, quadraticConvolutionError χ t * t ^ (-β - 1)| ≤
      81 * q * x ^ (1 / 2 - β) / (β - 1 / 2) := by
  have hp : -β - 1 / 2 < -1 := by linarith
  have hx0 : 0 < x := by linarith
  have hg := (integrableOn_Ioi_rpow_of_lt hp hx0).const_mul (81 * (q : ℝ))
  have hbound :
      ∀ᵐ t ∂volume.restrict (Set.Ioi x),
        ‖quadraticConvolutionError χ t * t ^ (-β - 1)‖ ≤
          81 * q * t ^ (-β - 1 / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hx0 ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc
      _ ≤ (81 * q * Real.sqrt t) * t ^ (-β - 1) :=
        mul_le_mul_of_nonneg_right
          (IsPrimitive.abs_quadraticConvolutionError_le χ hprim hχ (hx.trans ht.le))
          (Real.rpow_nonneg ht0.le _)
      _ = _ := by rw [mul_assoc, wu42_sqrt_mul_weight ht0]
  have h := norm_integral_le_of_norm_le hg hbound
  rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_rpow_of_lt hp hx0] at h
  rw [show -β - 1 / 2 + 1 = -(β - 1 / 2) by ring,
    div_neg, neg_div, neg_neg] at h
  convert h using 1
  ring_nf

private theorem wu42_mul_weight {t : ℝ} (ht : 0 < t) (β : ℝ) :
    t * t ^ (-β - 1) = t ^ (-β) := by
  calc
    _ = t ^ (1 : ℝ) * t ^ (-β - 1) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add ht]; congr 1; ring

private theorem wu42_mul_weight_main {t : ℝ} (ht : 0 < t) (β : ℝ) :
    t ^ (-β) * t = t ^ (1 - β) := by
  calc
    _ = t ^ (-β) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add ht]; congr 1; ring

theorem IsPrimitive.quadraticConvolutionWeightedSum_eq_product_add_tail
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hquad : χ ^ 2 = 1) {β x : ℝ}
    (hβ : 1 / 2 < β) (hβ1 : β ≠ 1) (hx : 1 ≤ x) :
    quadraticConvolutionWeightedSum χ β x =
      (χ.LFunction 1).re * x ^ (1 - β) / (1 - β) +
        (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ)).re +
        quadraticConvolutionError χ x * x ^ (-β) -
        β * ∫ t in Set.Ioi x, quadraticConvolutionError χ t * t ^ (-β - 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hE := IsPrimitive.integrableOn_real_quadraticConvolutionErrorKernel χ hprim hχ hβ
  have hEI : IntegrableOn
      (fun t : ℝ => quadraticConvolutionError χ t * t ^ (-β - 1))
      (Set.Ioc 1 x) := hE.mono_set Set.Ioc_subset_Ioi_self
  have hP : IntegrableOn (fun t : ℝ => (χ.LFunction 1).re * t ^ (-β))
      (Set.Ioc 1 x) :=
    ((wu42_rpow_continuousOn (-β) x).const_mul _).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hsplit :
      (∫ t in Set.Ioc (1 : ℝ) x,
        quadraticSiegelConvolutionSummatory χ ⌊t⌋₊ * t ^ (-β - 1)) =
      (∫ t in Set.Ioc (1 : ℝ) x,
        quadraticConvolutionError χ t * t ^ (-β - 1)) +
      (χ.LFunction 1).re * ∫ t in Set.Ioc (1 : ℝ) x, t ^ (-β) := by
    rw [← integral_const_mul, ← integral_add hEI hP]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    unfold quadraticConvolutionError
    rw [sub_mul, mul_assoc t _ _, mul_comm (χ.LFunction 1).re,
      ← mul_assoc t, wu42_mul_weight (lt_trans zero_lt_one ht.1)]
    ring
  have hpow :
      (∫ t in Set.Ioc (1 : ℝ) x, t ^ (-β)) =
        (x ^ (1 - β) - 1) / (1 - β) := by
    rw [← intervalIntegral.integral_of_le hx]
    rw [integral_rpow (Or.inr ⟨fun h => hβ1 (by linarith), by
      rw [Set.uIcc_of_le hx]
      simp⟩)]
    simp only [Real.one_rpow]
    rw [show -β + 1 = 1 - β by ring]
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hE hx
  rw [intervalIntegral.integral_of_le hx] at htail
  have hend :
      x ^ (-β) * quadraticSiegelConvolutionSummatory χ ⌊x⌋₊ =
        quadraticConvolutionError χ x * x ^ (-β) +
          (χ.LFunction 1).re * x ^ (1 - β) := by
    unfold quadraticConvolutionError
    rw [sub_mul, mul_assoc x _ _, mul_comm (χ.LFunction 1).re,
      ← mul_assoc x, mul_comm x (x ^ (-β)), wu42_mul_weight_main hx0]
    ring
  rw [quadraticConvolutionWeightedSum_eq_abel, hsplit, hpow, hend,
    IsPrimitive.re_riemannZeta_mul_LFunction_eq_real_errorIntegral χ hprim hχ hquad hβ hβ1,
    ← htail]
  have hden : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have hden' : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  field_simp
  ring

theorem IsPrimitive.abs_quadraticConvolutionWeightedSum_sub_main_sub_product_le
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hquad : χ ^ 2 = 1) {β x : ℝ}
    (hβ : 1 / 2 < β) (hβ1 : β ≠ 1) (hx : 1 ≤ x) :
    |quadraticConvolutionWeightedSum χ β x -
        (χ.LFunction 1).re * x ^ (1 - β) / (1 - β) -
        (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ)).re| ≤
      81 * q * (1 + β / (β - 1 / 2)) * x ^ (1 / 2 - β) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hβ0 : 0 ≤ β := by linarith
  have hend :
      |quadraticConvolutionError χ x * x ^ (-β)| ≤
        81 * q * x ^ (1 / 2 - β) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    calc
      _ ≤ (81 * q * Real.sqrt x) * x ^ (-β) :=
        mul_le_mul_of_nonneg_right
          (IsPrimitive.abs_quadraticConvolutionError_le χ hprim hχ hx)
          (Real.rpow_nonneg hx0.le _)
      _ = _ := by
        rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
        congr 2
  have htail :
      |β * ∫ t in Set.Ioi x, quadraticConvolutionError χ t * t ^ (-β - 1)| ≤
        β * (81 * q * x ^ (1 / 2 - β) / (β - 1 / 2)) := by
    rw [abs_mul, abs_of_nonneg hβ0]
    exact mul_le_mul_of_nonneg_left
      (IsPrimitive.abs_quadraticConvolutionError_tail_le χ hprim hχ hβ hx) hβ0
  rw [IsPrimitive.quadraticConvolutionWeightedSum_eq_product_add_tail χ hprim hχ
    hquad hβ hβ1 hx]
  calc
    _ = |quadraticConvolutionError χ x * x ^ (-β) -
        β * ∫ t in Set.Ioi x, quadraticConvolutionError χ t * t ^ (-β - 1)| := by
      congr 1
      ring
    _ ≤ |quadraticConvolutionError χ x * x ^ (-β)| +
        |β * ∫ t in Set.Ioi x, quadraticConvolutionError χ t * t ^ (-β - 1)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (quadraticConvolutionError χ x * x ^ (-β)) 0
          (β * ∫ t in Set.Ioi x, quadraticConvolutionError χ t * t ^ (-β - 1))
    _ ≤ 81 * q * x ^ (1 / 2 - β) +
        β * (81 * q * x ^ (1 / 2 - β) / (β - 1 / 2)) := add_le_add hend htail
    _ = _ := by ring

end AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4QuadraticSmallValueRealZero

open Complex Finset Filter

open scoped Topology

namespace AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

open DirichletCharacter

variable {q : ℕ} [NeZero q]

omit [NeZero q] in

theorem one_le_quadraticConvolutionWeightedSum
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1)
    (β : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ quadraticConvolutionWeightedSum χ β x := by
  have hcoeff : quadraticSiegelConvolution χ 1 = 1 := by
    unfold quadraticSiegelConvolution
    rw [χ.isMultiplicative_zetaMul.map_one]
    rfl
  calc
    (1 : ℝ) = quadraticSiegelConvolution χ 1 * (1 : ℝ) ^ (-β) := by
      rw [hcoeff, Real.one_rpow, mul_one]
    _ ≤ quadraticConvolutionWeightedSum χ β x := by
      unfold quadraticConvolutionWeightedSum
      simpa only [Nat.cast_one] using Finset.single_le_sum
        (f := fun n : ℕ => quadraticSiegelConvolution χ n * (n : ℝ) ^ (-β))
        (fun n _ => mul_nonneg (quadraticSiegelConvolution_nonneg χ hquad n)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        (mem_Icc.mpr ⟨le_rfl, (Nat.one_le_floor_iff _).mpr hx⟩)

private theorem wu43_conductor_cutoff_one_le (q : ℕ) [NeZero q] :
    1 ≤ (648 * (q : ℝ)) ^ (4 : ℕ) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ 648 * q)

theorem quadraticConvolution_weighted_error_at_cutoff_le
    {β : ℝ} (hβ : 3 / 4 ≤ β) :
    81 * q * (1 + β / (β - 1 / 2)) *
        ((648 * (q : ℝ)) ^ (4 : ℕ)) ^ (1 / 2 - β) ≤ 1 / 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ha : (0 : ℝ) < 648 * q := by positivity
  have hratio : β / (β - 1 / 2) ≤ 3 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hpow :
      ((648 * (q : ℝ)) ^ (4 : ℕ)) ^ (1 / 2 - β) ≤ (648 * (q : ℝ))⁻¹ := by
    calc
      _ ≤ ((648 * (q : ℝ)) ^ (4 : ℕ)) ^ (-1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (wu43_conductor_cutoff_one_le q) (by linarith)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
        norm_num [Real.rpow_neg_one]
  calc
    _ ≤ (81 * (q : ℝ) * 4) * (648 * (q : ℝ))⁻¹ := by gcongr; linarith
    _ = 1 / 2 := by field_simp; ring

theorem IsPrimitive.re_zeta_mul_LFunction_pos_of_small_value
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hquad : χ ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hsmall : (χ.LFunction 1).re ≤
      ε / (4 * (648 * (q : ℝ)) ^ (4 * ε))) :
    0 < (riemannZeta ((1 - ε : ℝ) : ℂ) * χ.LFunction ((1 - ε : ℝ) : ℂ)).re := by
  let x : ℝ := (648 * (q : ℝ)) ^ (4 : ℕ)
  have hx : 1 ≤ x := wu43_conductor_cutoff_one_le q
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpower : x ^ ε = (648 * (q : ℝ)) ^ (4 * ε) := by
    rw [Real.rpow_mul (by positivity)]
    norm_num [x]
  have hmain :
      (χ.LFunction 1).re * x ^ ε / ε ≤ 1 / 4 := by
    have hp : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
    rw [← hpower, le_div_iff₀ (by positivity : 0 < 4 * x ^ ε)] at hsmall
    rw [div_le_iff₀ hε]
    nlinarith only [hsmall]
  have hweight := one_le_quadraticConvolutionWeightedSum χ hquad (1 - ε) hx
  have herr := IsPrimitive.abs_quadraticConvolutionWeightedSum_sub_main_sub_product_le
    χ hprim hχ hquad (β := 1 - ε) (by linarith) (by linarith) hx
  have hpay := quadraticConvolution_weighted_error_at_cutoff_le (q := q)
    (β := 1 - ε) (by linarith)
  have hupper := (le_abs_self _).trans (herr.trans hpay)
  rw [show 1 - (1 - ε) = ε by ring] at hupper
  linarith

theorem exists_zeta_negative_left_neighborhood :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (riemannZeta ((1 - ε : ℝ) : ℂ)).re < 0 := by
  have hc : Continuous (fun t : ℝ => (riemannZeta₁ (t : ℂ)).re) :=
    Complex.continuous_re.comp (differentiable_riemannZeta₁.continuous.comp
      Complex.continuous_ofReal)
  have he : ∀ᶠ t : ℝ in 𝓝 1, 0 < (riemannZeta₁ (t : ℂ)).re :=
    continuousAt_const.eventually_lt hc.continuousAt (by simp [riemannZeta₁_one])
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min (r / 2) (1 / 4), lt_min (by positivity) (by norm_num),
    min_le_right _ _, ?_⟩
  intro ε hε hε₀
  have hεr : ε < r := by
    have := hε₀.trans (min_le_left _ _)
    linarith
  have hpos : 0 < (riemannZeta₁ ((1 - ε : ℝ) : ℂ)).re := by
    apply hball
    simpa [Real.dist_eq, abs_of_pos hε] using hεr
  have hs : ((1 - ε : ℝ) : ℂ) ≠ 1 := by
    exact_mod_cast (show 1 - ε ≠ 1 by linarith)
  have hform :
      (riemannZeta ((1 - ε : ℝ) : ℂ)).re =
        (1 - ε - 1)⁻¹ * (riemannZeta₁ ((1 - ε : ℝ) : ℂ)).re := by
    rw [riemannZeta_eq_inv_sub_mul hs]
    have hsub : ((1 - ε : ℝ) : ℂ) - 1 = ((1 - ε - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, ← ofReal_inv, re_ofReal_mul]
  rw [hform]
  rw [show 1 - ε - 1 = -ε by ring, inv_neg]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hε)) hpos

theorem exists_uniform_small_value_real_zero_neighborhood :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
        (χ.LFunction 1).re ≤ ε / (4 * (648 * (q : ℝ)) ^ (4 * ε)) →
        ∃ β : ℝ, β ∈ Set.Ioo (1 - ε) 1 ∧ χ.LFunction (β : ℂ) = 0 := by
  obtain ⟨ε₀, hε₀, hε₀4, hzeta⟩ := exists_zeta_negative_left_neighborhood
  refine ⟨ε₀, hε₀, hε₀4, ?_⟩
  intro ε hε hεbound q _ χ hprim hχ hquad hsmall
  have hε4 := hεbound.trans hε₀4
  have hLpos := LFunction_apply_one_re_pos_of_sq_eq_one hquad hχ
  have hprod := IsPrimitive.re_zeta_mul_LFunction_pos_of_small_value
    χ hprim hχ hquad hε hε4 hsmall
  have hreal := LFunction_ofReal_im_eq_zero_of_sq_eq_one χ hχ hquad (1 - ε)
    (by linarith)
  rw [mul_re, hreal, mul_zero, sub_zero] at hprod
  have hLneg : (χ.LFunction ((1 - ε : ℝ) : ℂ)).re < 0 :=
    neg_of_mul_pos_right hprod (hzeta ε hε hεbound).le
  have hc : Continuous (fun t : ℝ => (χ.LFunction (t : ℂ)).re) :=
    Complex.continuous_re.comp ((χ.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  obtain ⟨β, hβ, hzero⟩ := intermediate_value_Icc (show 1 - ε ≤ 1 by linarith)
    hc.continuousOn ⟨hLneg.le, by simpa using hLpos.le⟩
  have hβleft : 1 - ε < β := by
    rcases hβ.1.eq_or_lt with h | h
    · rw [← h] at hzero
      linarith
    · exact h
  have hβright : β < 1 := by
    rcases hβ.2.eq_or_lt with h | h
    · rw [h] at hzero
      simp only [ofReal_one] at hzero
      linarith
    · exact h
  refine ⟨β, ⟨hβleft, hβright⟩, ?_⟩
  apply Complex.ext
  · exact hzero
  · exact LFunction_ofReal_im_eq_zero_of_sq_eq_one χ hχ hquad β (by linarith)

end AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4TwoCharacterWeightedSum

open Complex Finset Filter MeasureTheory

open scoped Topology

namespace AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

open DirichletCharacter

variable {q : ℕ} [NeZero q]

noncomputable def twoCharacterWeightedSum
    (χ ψ : DirichletCharacter ℂ q) (β x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (twoCharacterConvolution χ ψ n).re * (n : ℝ) ^ (-β)

omit [NeZero q] in

private theorem wu38_convolution_sum_from_zero (χ ψ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ n ∈ Icc 0 N, (twoCharacterConvolution χ ψ n).re =
      (twoCharacterSummatory χ ψ N).re := by
  rw [← insert_Icc_add_one_left_eq_Icc (Nat.zero_le N), sum_insert (by simp)]
  simp [twoCharacterSummatory, Complex.re_sum]

private theorem wu38_rpow_continuousOn (β x : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ β) (Set.Icc 1 x) := by
  intro t ht
  exact (Real.continuousAt_rpow_const _ _
    (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)))).continuousWithinAt

omit [NeZero q] in

theorem twoCharacterWeightedSum_eq_abel
    (χ ψ : DirichletCharacter ℂ q) (β x : ℝ) :
    twoCharacterWeightedSum χ ψ β x =
      x ^ (-β) * (twoCharacterSummatory χ ψ ⌊x⌋₊).re +
        β * ∫ t in Set.Ioc (1 : ℝ) x,
          (twoCharacterSummatory χ ψ ⌊t⌋₊).re * t ^ (-β - 1) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc 1 x) :
      HasDerivAt (fun t : ℝ => t ^ (-β)) (-β * t ^ (-β - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)))
  have hint : IntegrableOn (deriv (fun t : ℝ => t ^ (-β))) (Set.Icc 1 x) :=
    (((wu38_rpow_continuousOn (-β - 1) x).const_mul (-β)).integrableOn_Icc).congr_fun
      (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have h := sum_mul_eq_sub_integral_mul₀ (fun n => (twoCharacterConvolution χ ψ n).re)
    (by simp) x (fun t ht => (hd t ht).differentiableAt) hint
  have hs :
      (∑ n ∈ Icc 0 ⌊x⌋₊, (n : ℝ) ^ (-β) * (twoCharacterConvolution χ ψ n).re) =
        twoCharacterWeightedSum χ ψ β x := by
    rw [← insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊), sum_insert (by simp)]
    simp [twoCharacterWeightedSum, mul_comm]
  rw [hs, wu38_convolution_sum_from_zero] at h
  have hi :
      (∫ t in Set.Ioc (1 : ℝ) x, deriv (fun t : ℝ => t ^ (-β)) t *
          ∑ n ∈ Icc 0 ⌊t⌋₊, (twoCharacterConvolution χ ψ n).re) =
      -β * ∫ t in Set.Ioc (1 : ℝ) x,
        (twoCharacterSummatory χ ψ ⌊t⌋₊).re * t ^ (-β - 1) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le, ht.2⟩).deriv, wu38_convolution_sum_from_zero]
    ring
  rw [hi] at h
  linarith

theorem re_twoCharacterErrorKernel_ofReal
    (χ ψ : DirichletCharacter ℂ q) (β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (twoCharacterErrorKernel χ ψ (β : ℂ) t).re =
      (twoCharacterError χ ψ t).re * t ^ (-β - 1) := by
  have hp : (t : ℂ) ^ (-((β : ℂ) + 1)) = ((t ^ (-β - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow ht]
    congr 1
    push_cast
    ring
  rw [twoCharacterErrorKernel, hp, re_mul_ofReal]

theorem integrableOn_re_twoCharacterErrorKernel
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {β : ℝ} (hβ : 3 / 4 < β) :
    IntegrableOn (fun t : ℝ => (twoCharacterError χ ψ t).re * t ^ (-β - 1))
      (Set.Ioi (1 : ℝ)) := by
  have h := (integrableOn_twoCharacterErrorKernel χ ψ hχ hχquad hψ hprod
    (s := (β : ℂ)) hβ).re
  exact IntegrableOn.congr_fun h
    (fun t ht => re_twoCharacterErrorKernel_ofReal χ ψ β
      (le_of_lt (lt_trans zero_lt_one ht))) measurableSet_Ioi

theorem re_twoCharacter_product_eq_errorIntegral
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {β : ℝ} (hβ : 3 / 4 < β) (hβ1 : β ≠ 1) :
    (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ) * ψ.LFunction (β : ℂ) *
        (χ * ψ).LFunction (β : ℂ)).re =
      (twoCharacterResidue χ ψ).re * β / (β - 1) +
        β * ∫ t in Set.Ioi (1 : ℝ), (twoCharacterError χ ψ t).re * t ^ (-β - 1) := by
  have h := twoCharacter_product_eq_errorIntegral χ ψ hχ hχquad hψ hprod
    (s := (β : ℂ)) hβ (by exact_mod_cast hβ1)
  have hI :
      (twoCharacterErrorIntegral χ ψ (β : ℂ)).re =
        ∫ t in Set.Ioi (1 : ℝ), (twoCharacterError χ ψ t).re * t ^ (-β - 1) := by
    calc
      _ = ∫ t in Set.Ioi (1 : ℝ), (twoCharacterErrorKernel χ ψ (β : ℂ) t).re :=
        (integral_re
          (integrableOn_twoCharacterErrorKernel χ ψ hχ hχquad hψ hprod
            (s := (β : ℂ)) hβ)).symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioi fun t ht =>
        re_twoCharacterErrorKernel_ofReal χ ψ β (le_of_lt (lt_trans zero_lt_one ht))
  rw [h, add_re, re_ofReal_mul, hI]
  congr 1
  rw [← ofReal_one, ← ofReal_sub, div_ofReal_re, re_mul_ofReal]

theorem abs_re_twoCharacterError_le
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {t : ℝ} (ht : 1 ≤ t) :
    |(twoCharacterError χ ψ t).re| ≤ 308 * (q : ℝ) ^ 3 * t ^ (3 / 4 : ℝ) :=
  (abs_re_le_norm _).trans (norm_twoCharacterError_le χ ψ hχ hχquad hψ hprod ht)

private theorem wu38_rpow_mul_weight {t : ℝ} (ht : 0 < t) (β : ℝ) :
    t ^ (3 / 4 : ℝ) * t ^ (-β - 1) = t ^ (-β - 1 / 4) := by
  rw [← Real.rpow_add ht]
  congr 1
  ring

theorem abs_re_twoCharacterError_tail_le
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {β x : ℝ} (hβ : 3 / 4 < β) (hx : 1 ≤ x) :
    |∫ t in Set.Ioi x, (twoCharacterError χ ψ t).re * t ^ (-β - 1)| ≤
      308 * (q : ℝ) ^ 3 * x ^ (3 / 4 - β) / (β - 3 / 4) := by
  have hp : -β - 1 / 4 < -1 := by linarith
  have hx0 : 0 < x := by linarith
  have hg := (integrableOn_Ioi_rpow_of_lt hp hx0).const_mul (308 * (q : ℝ) ^ 3)
  have hbound :
      ∀ᵐ t ∂volume.restrict (Set.Ioi x),
        ‖(twoCharacterError χ ψ t).re * t ^ (-β - 1)‖ ≤
          308 * (q : ℝ) ^ 3 * t ^ (-β - 1 / 4) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hx0 ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc
      _ ≤ (308 * (q : ℝ) ^ 3 * t ^ (3 / 4 : ℝ)) * t ^ (-β - 1) :=
        mul_le_mul_of_nonneg_right
          (abs_re_twoCharacterError_le χ ψ hχ hχquad hψ hprod (hx.trans ht.le))
          (Real.rpow_nonneg ht0.le _)
      _ = _ := by rw [mul_assoc, wu38_rpow_mul_weight ht0]
  have h := norm_integral_le_of_norm_le hg hbound
  rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_rpow_of_lt hp hx0] at h
  rw [show -β - 1 / 4 + 1 = -(β - 3 / 4) by ring,
    div_neg, neg_div, neg_neg] at h
  convert h using 1
  ring_nf

private theorem wu38_mul_weight {t : ℝ} (ht : 0 < t) (β : ℝ) :
    t * t ^ (-β - 1) = t ^ (-β) := by
  calc
    _ = t ^ (1 : ℝ) * t ^ (-β - 1) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add ht]; congr 1; ring

private theorem wu38_mul_weight_main {t : ℝ} (ht : 0 < t) (β : ℝ) :
    t ^ (-β) * t = t ^ (1 - β) := by
  calc
    _ = t ^ (-β) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add ht]; congr 1; ring

theorem twoCharacterWeightedSum_eq_product_add_tail
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {β x : ℝ}
    (hβ : 3 / 4 < β) (hβ1 : β ≠ 1) (hx : 1 ≤ x) :
    twoCharacterWeightedSum χ ψ β x =
      (twoCharacterResidue χ ψ).re * x ^ (1 - β) / (1 - β) +
        (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ) * ψ.LFunction (β : ℂ) *
          (χ * ψ).LFunction (β : ℂ)).re +
        (twoCharacterError χ ψ x).re * x ^ (-β) -
        β * ∫ t in Set.Ioi x, (twoCharacterError χ ψ t).re * t ^ (-β - 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hE := integrableOn_re_twoCharacterErrorKernel χ ψ hχ hχquad hψ hprod hβ
  have hEI : IntegrableOn
      (fun t : ℝ => (twoCharacterError χ ψ t).re * t ^ (-β - 1))
      (Set.Ioc 1 x) := hE.mono_set Set.Ioc_subset_Ioi_self
  have hP : IntegrableOn (fun t : ℝ => (twoCharacterResidue χ ψ).re * t ^ (-β))
      (Set.Ioc 1 x) :=
    ((wu38_rpow_continuousOn (-β) x).const_mul _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsplit :
      (∫ t in Set.Ioc (1 : ℝ) x,
        (twoCharacterSummatory χ ψ ⌊t⌋₊).re * t ^ (-β - 1)) =
      (∫ t in Set.Ioc (1 : ℝ) x, (twoCharacterError χ ψ t).re * t ^ (-β - 1)) +
      (twoCharacterResidue χ ψ).re * ∫ t in Set.Ioc (1 : ℝ) x, t ^ (-β) := by
    rw [← integral_const_mul, ← integral_add hEI hP]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    simp only [twoCharacterError, sub_re, re_ofReal_mul]
    rw [sub_mul, mul_assoc t _ _, mul_comm (twoCharacterResidue χ ψ).re,
      ← mul_assoc t, wu38_mul_weight (lt_trans zero_lt_one ht.1)]
    ring
  have hpow :
      (∫ t in Set.Ioc (1 : ℝ) x, t ^ (-β)) = (x ^ (1 - β) - 1) / (1 - β) := by
    rw [← intervalIntegral.integral_of_le hx]
    rw [integral_rpow (Or.inr ⟨fun h => hβ1 (by linarith), by
      rw [Set.uIcc_of_le hx]
      simp⟩)]
    simp only [Real.one_rpow]
    rw [show -β + 1 = 1 - β by ring]
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hE hx
  rw [intervalIntegral.integral_of_le hx] at htail
  have hend :
      x ^ (-β) * (twoCharacterSummatory χ ψ ⌊x⌋₊).re =
        (twoCharacterError χ ψ x).re * x ^ (-β) +
          (twoCharacterResidue χ ψ).re * x ^ (1 - β) := by
    simp only [twoCharacterError, sub_re, re_ofReal_mul]
    rw [sub_mul, mul_assoc x _ _, mul_comm (twoCharacterResidue χ ψ).re,
      ← mul_assoc x, mul_comm x (x ^ (-β)), wu38_mul_weight_main hx0]
    ring
  rw [twoCharacterWeightedSum_eq_abel, hsplit, hpow, hend,
    re_twoCharacter_product_eq_errorIntegral χ ψ hχ hχquad hψ hprod hβ hβ1, ← htail]
  have hden : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have hden' : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  field_simp
  ring

theorem abs_twoCharacterWeightedSum_sub_main_sub_product_le
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {β x : ℝ}
    (hβ : 3 / 4 < β) (hβ1 : β ≠ 1) (hx : 1 ≤ x) :
    |twoCharacterWeightedSum χ ψ β x -
        (twoCharacterResidue χ ψ).re * x ^ (1 - β) / (1 - β) -
        (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ) * ψ.LFunction (β : ℂ) *
          (χ * ψ).LFunction (β : ℂ)).re| ≤
      308 * (q : ℝ) ^ 3 * (1 + β / (β - 3 / 4)) * x ^ (3 / 4 - β) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hβ0 : 0 ≤ β := by linarith
  have hend :
      |(twoCharacterError χ ψ x).re * x ^ (-β)| ≤
        308 * (q : ℝ) ^ 3 * x ^ (3 / 4 - β) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    calc
      _ ≤ (308 * (q : ℝ) ^ 3 * x ^ (3 / 4 : ℝ)) * x ^ (-β) :=
        mul_le_mul_of_nonneg_right (abs_re_twoCharacterError_le χ ψ hχ hχquad hψ hprod hx)
          (Real.rpow_nonneg hx0.le _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hx0]
        congr 2
  have htail :
      |β * ∫ t in Set.Ioi x, (twoCharacterError χ ψ t).re * t ^ (-β - 1)| ≤
        β * (308 * (q : ℝ) ^ 3 * x ^ (3 / 4 - β) / (β - 3 / 4)) := by
    rw [abs_mul, abs_of_nonneg hβ0]
    exact mul_le_mul_of_nonneg_left
      (abs_re_twoCharacterError_tail_le χ ψ hχ hχquad hψ hprod hβ hx) hβ0
  rw [twoCharacterWeightedSum_eq_product_add_tail χ ψ hχ hχquad hψ hprod hβ hβ1 hx]
  calc
    _ = |(twoCharacterError χ ψ x).re * x ^ (-β) -
        β * ∫ t in Set.Ioi x, (twoCharacterError χ ψ t).re * t ^ (-β - 1)| := by
      congr 1
      ring
    _ ≤ |(twoCharacterError χ ψ x).re * x ^ (-β)| +
        |β * ∫ t in Set.Ioi x, (twoCharacterError χ ψ t).re * t ^ (-β - 1)| :=
      abs_sub _ _
    _ ≤ 308 * (q : ℝ) ^ 3 * x ^ (3 / 4 - β) +
        β * (308 * (q : ℝ) ^ 3 * x ^ (3 / 4 - β) / (β - 3 / 4)) := by
      exact add_le_add hend htail
    _ = _ := by ring

omit [NeZero q] in

theorem one_le_twoCharacterWeightedSum
    (χ ψ : DirichletCharacter ℂ q) (hχquad : χ ^ 2 = 1) (hψquad : ψ ^ 2 = 1)
    (β : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ twoCharacterWeightedSum χ ψ β x := by
  have hfloor : 1 ≤ ⌊x⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using hx)
  have h := Finset.single_le_sum
    (f := fun n : ℕ => (twoCharacterConvolution χ ψ n).re * (n : ℝ) ^ (-β))
    (s := Finset.Icc 1 ⌊x⌋₊) (a := 1)
    (fun n _ => mul_nonneg (twoCharacterConvolution_re_nonneg hχquad hψquad n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (by simp [hfloor])
  simpa [twoCharacterConvolution_one, twoCharacterWeightedSum] using h

theorem twoCharacter_weighted_error_at_large_endpoint_le
    {β : ℝ} (hβ : 7 / 8 ≤ β) :
    308 * (q : ℝ) ^ 3 * (1 + β / (β - 3 / 4)) *
        ((5000 * (q : ℝ) ^ 3) ^ 8) ^ (3 / 4 - β) ≤ 1 / 2 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq3 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ hq
  have hbase : 1 ≤ 5000 * (q : ℝ) ^ 3 := by linarith
  have hx : 1 ≤ (5000 * (q : ℝ) ^ 3) ^ 8 := one_le_pow₀ hbase
  have hden : 0 < β - 3 / 4 := by linarith
  have hratio : 1 + β / (β - 3 / 4) ≤ 8 := by
    have hr : β / (β - 3 / 4) ≤ 7 := (div_le_iff₀ hden).mpr (by linarith)
    linarith
  have hpower :
      ((5000 * (q : ℝ) ^ 3) ^ 8) ^ (3 / 4 - β) ≤
        (5000 * (q : ℝ) ^ 3)⁻¹ := by
    calc
      _ ≤ ((5000 * (q : ℝ) ^ 3) ^ 8) ^ (-1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num [Real.rpow_neg_one]
  calc
    _ ≤ (308 * (q : ℝ) ^ 3 * 8) * (5000 * (q : ℝ) ^ 3)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hpower
        (by positivity) (by positivity)
    _ = 308 * 8 / 5000 := by
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ _ := by norm_num

theorem twoCharacterResidue_re_lower_bound_of_real_zero
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (hχquad : χ ^ 2 = 1) (hψquad : ψ ^ 2 = 1) (hne : χ ≠ ψ)
    {β : ℝ} (hβ : 7 / 8 ≤ β) (hβ1 : β < 1)
    (hzero : χ.LFunction (β : ℂ) = 0 ∨ ψ.LFunction (β : ℂ) = 0 ∨
      (χ * ψ).LFunction (β : ℂ) = 0) :
    (1 - β) / (2 * ((5000 * (q : ℝ) ^ 3) ^ 8) ^ (1 - β)) ≤
      (twoCharacterResidue χ ψ).re := by
  let x : ℝ := (5000 * (q : ℝ) ^ 3) ^ 8
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq3 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ hq
  have hx : 1 ≤ x := one_le_pow₀ (show 1 ≤ 5000 * (q : ℝ) ^ 3 by linarith)
  have hprod := mul_ne_one_of_quadratic_ne hψquad hne
  have hconstant :
      (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ) * ψ.LFunction (β : ℂ) *
        (χ * ψ).LFunction (β : ℂ)).re = 0 := by
    rcases hzero with hzero | hzero | hzero <;> simp [hzero]
  have herr := abs_twoCharacterWeightedSum_sub_main_sub_product_le
    χ ψ hχ hχquad hψ hprod (show 3 / 4 < β by linarith) hβ1.ne hx
  rw [hconstant, sub_zero] at herr
  have herr' : |twoCharacterWeightedSum χ ψ β x -
      (twoCharacterResidue χ ψ).re * x ^ (1 - β) / (1 - β)| ≤ 1 / 2 :=
    herr.trans (twoCharacter_weighted_error_at_large_endpoint_le (q := q) hβ)
  have hsum := one_le_twoCharacterWeightedSum χ ψ hχquad hψquad β hx
  have hmain : (1 / 2 : ℝ) ≤ (twoCharacterResidue χ ψ).re * x ^ (1 - β) / (1 - β) := by
    linarith [(abs_le.mp herr').2]
  have hd : 0 < 1 - β := by linarith
  have hp : 0 < x ^ (1 - β) := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx) _
  apply (div_le_iff₀ (mul_pos (by norm_num) hp)).mpr
  have hm := (le_div_iff₀ hd).mp hmain
  dsimp only [x] at hm ⊢
  nlinarith

end AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4TwoCharacterFixedWitness

open Complex Finset Filter

open scoped Topology

namespace DirichletCharacter

theorem LFunction_one_eq_of_nat_values_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (heq : ∀ n : ℕ, χ n = ψ n) :
    χ.LFunction 1 = ψ.LFunction 1 := by
  have hχlim := DirichletLConditionalValueSeries.tendsto_sum_range_orderedValueSeries
    χ hχ 1 (by norm_num)
  have hψlim := DirichletLConditionalValueSeries.tendsto_sum_range_orderedValueSeries
    ψ hψ 1 (by norm_num)
  rw [DirichletLConditionalValueSeries.orderedValueSeries_eq_LFunction_of_re_pos] at hχlim hψlim
  simp only [heq] at hχlim
  exact tendsto_nhds_unique hχlim hψlim

end DirichletCharacter

namespace AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

open DirichletCharacter

theorem original_value_lower_bound_of_common_level_real_zero
    {q Q : ℕ} [NeZero q] [NeZero Q] (hq : q ∣ Q)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hχquad : χ ^ 2 = 1) (hψquad : ψ ^ 2 = 1)
    (hne : changeLevel hq χ ≠ ψ) {β a : ℝ}
    (hβ : 7 / 8 ≤ β) (hβ1 : β < 1) (hzero : ψ.LFunction (β : ℂ) = 0)
    (ha : 0 < a) :
    ((1 - β) / (2 * (5000 : ℝ) ^ (8 * (1 - β)) * (3 + 1 / a) ^ 3)) *
        (Q : ℝ) ^ (-(24 * (1 - β) + 3 * a)) ≤ (χ.LFunction 1).re := by
  have hχQ : changeLevel hq χ ≠ 1 :=
    fun h => hχ ((changeLevel_eq_one_iff hq).mp h)
  have hχQquad := sq_changeLevel_eq_one hq hχquad
  have hprod := mul_ne_one_of_quadratic_ne hψquad hne
  have hlower := twoCharacterResidue_re_lower_bound_of_real_zero
    (changeLevel hq χ) ψ hχQ hψ hχQquad hψquad hne hβ hβ1
    (Or.inr (Or.inl hzero))
  have hupper := twoCharacterResidue_re_le_original_value_mul_subpower
    hq χ ψ hχ hχquad hψ hprod ha
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hendpoint :
      ((5000 * (Q : ℝ) ^ 3) ^ 8) ^ (1 - β) =
        (5000 : ℝ) ^ (8 * (1 - β)) * (Q : ℝ) ^ (24 * (1 - β)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    congr 2
    ring
  have hpow :
      (Q : ℝ) ^ (3 * a) * (Q : ℝ) ^ (24 * (1 - β)) =
        (Q : ℝ) ^ (24 * (1 - β) + 3 * a) := by
    rw [← Real.rpow_add hQ, add_comm]
  have h := (div_le_iff₀ (by positivity :
      0 < 2 * ((5000 * (Q : ℝ) ^ 3) ^ 8) ^ (1 - β))).mp
    (hlower.trans hupper)
  rw [hendpoint] at h
  have h' :
      1 - β ≤ (χ.LFunction 1).re *
        (2 * (5000 : ℝ) ^ (8 * (1 - β)) * (3 + 1 / a) ^ 3) *
        (Q : ℝ) ^ (24 * (1 - β) + 3 * a) := by
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hpow]; ring
  rw [Real.rpow_neg hQ.le, ← div_eq_mul_inv, div_div]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [mul_assoc] using h'

theorem exists_fixed_witness_distinct_lower_bound
    {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hψprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) (hψquad : ψ ^ 2 = 1)
    {β a : ℝ} (hβ : 7 / 8 ≤ β) (hβ1 : β < 1)
    (hzero : ψ.LFunction (β : ℂ) = 0) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 → (∃ n : ℕ, χ n ≠ ψ n) →
        c * (q : ℝ) ^ (-(24 * (1 - β) + 3 * a)) ≤ (χ.LFunction 1).re := by
  let e : ℝ := 24 * (1 - β) + 3 * a
  let k : ℝ := (1 - β) /
    (2 * (5000 : ℝ) ^ (8 * (1 - β)) * (3 + 1 / a) ^ 3)
  have hk : 0 < k := by dsimp [k]; positivity
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  refine ⟨k * (r : ℝ) ^ (-e), mul_pos hk (Real.rpow_pos_of_pos hr _), ?_⟩
  intro q _ χ hχprim hχ hχquad hne
  let hqQ : q ∣ q * r := dvd_mul_right q r
  let hrQ : r ∣ q * r := dvd_mul_left r q
  have hψQ : changeLevel hrQ ψ ≠ 1 :=
    fun h => hψ ((changeLevel_eq_one_iff hrQ).mp h)
  have hneQ := changeLevel_ne_of_primitive_values hqQ hrQ χ ψ hχprim hψprim hne
  have hzeroQ := (LFunction_changeLevel_real_eq_zero_iff hrQ ψ
    (by linarith : 0 < β) (Or.inl hψ)).mpr hzero
  have h := original_value_lower_bound_of_common_level_real_zero hqQ χ
    (changeLevel hrQ ψ) hχ hψQ hχquad (sq_changeLevel_eq_one hrQ hψquad)
    hneQ hβ hβ1 hzeroQ ha
  change k * ((q * r : ℕ) : ℝ) ^ (-e) ≤ _ at h
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg q) hr.le] at h
  calc
    _ = _ := by ring
    _ ≤ _ := h

theorem exists_fixed_witness_lower_bound
    {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hψprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) (hψquad : ψ ^ 2 = 1)
    {β a : ℝ} (hβ : 7 / 8 ≤ β) (hβ1 : β < 1)
    (hzero : ψ.LFunction (β : ℂ) = 0) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
        c * (q : ℝ) ^ (-(24 * (1 - β) + 3 * a)) ≤ (χ.LFunction 1).re := by
  obtain ⟨c, hc, hcomp⟩ := exists_fixed_witness_distinct_lower_bound
    ψ hψprim hψ hψquad hβ hβ1 hzero ha
  have hL := LFunction_apply_one_re_pos_of_sq_eq_one hψquad hψ
  refine ⟨min c (ψ.LFunction 1).re, lt_min hc hL, ?_⟩
  intro q _ χ hχprim hχ hχquad
  by_cases hne : ∃ n : ℕ, χ n ≠ ψ n
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg q) _)).trans
        (hcomp q χ hχprim hχ hχquad hne)
  · have heq : ∀ n : ℕ, χ n = ψ n := by simpa only [not_exists, not_not] using hne
    rw [LFunction_one_eq_of_nat_values_eq χ ψ hχ hψ heq]
    have hp : (q : ℝ) ^ (-(24 * (1 - β) + 3 * a)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      · linarith
    calc
      _ ≤ (ψ.LFunction 1).re * (q : ℝ) ^ (-(24 * (1 - β) + 3 * a)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
      _ ≤ (ψ.LFunction 1).re := mul_le_of_le_one_right hL.le hp

end AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4SiegelLowerBound

open Complex

namespace AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

open DirichletCharacter

theorem exists_uniform_quadratic_LFunction_one_lower_bound
    (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
        c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re := by
  obtain ⟨ε₀, hε₀, _hε₀4, hsmall⟩ :=
    exists_uniform_small_value_real_zero_neighborhood
  let ε : ℝ := min ε₀ (min (1 / 8) (η / 100))
  have hε : 0 < ε := lt_min hε₀ (lt_min (by norm_num) (by positivity))
  have hε₀bound : ε ≤ ε₀ := min_le_left _ _
  have hε8 : ε ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η / 100 := (min_le_right _ _).trans (min_le_right _ _)
  by_cases hw : ∃ (r : ℕ) (_ : NeZero r) (ψ : DirichletCharacter ℂ r) (β : ℝ),
      ψ.IsPrimitive ∧ ψ ≠ 1 ∧ ψ ^ 2 = 1 ∧
        β ∈ Set.Ioo (1 - ε) 1 ∧ ψ.LFunction (β : ℂ) = 0
  · obtain ⟨r, hr, ψ, β, hψprim, hψ, hψquad, hβ, hzero⟩ := hw
    obtain ⟨c, hc, hcomp⟩ := exists_fixed_witness_lower_bound
      ψ hψprim hψ hψquad (by linarith [hβ.1] : 7 / 8 ≤ β)
      hβ.2 hzero (by positivity : 0 < η / 6)
    refine ⟨c, hc, ?_⟩
    intro q _ χ hχprim hχ hχquad
    have hq : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hp : (q : ℝ) ^ (-η) ≤
        (q : ℝ) ^ (-(24 * (1 - β) + 3 * (η / 6))) :=
      Real.rpow_le_rpow_of_exponent_le hq (by linarith [hβ.1])
    exact (mul_le_mul_of_nonneg_left hp hc.le).trans (hcomp q χ hχprim hχ hχquad)
  · let c : ℝ := ε / (4 * (648 : ℝ) ^ (4 * ε))
    have hc : 0 < c := by dsimp [c]; positivity
    refine ⟨c, hc, ?_⟩
    intro q hqinst χ hχprim hχ hχquad
    have hq : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq
    have hlarge : ε / (4 * (648 * (q : ℝ)) ^ (4 * ε)) <
        (χ.LFunction 1).re := by
      by_contra h
      obtain ⟨β, hβ, hzero⟩ := hsmall ε hε hε₀bound q χ hχprim hχ hχquad (not_lt.mp h)
      exact hw ⟨q, hqinst, χ, β, hχprim, hχ, hχquad, hβ, hzero⟩
    have hthreshold :
        c * (q : ℝ) ^ (-(4 * ε)) = ε / (4 * (648 * (q : ℝ)) ^ (4 * ε)) := by
      dsimp [c]
      simp only [Real.rpow_neg hq0.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 648) hq0.le,
        div_eq_mul_inv, mul_inv_rev]
      ring
    calc
      c * (q : ℝ) ^ (-η) ≤ c * (q : ℝ) ^ (-(4 * ε)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) hc.le
      _ = _ := hthreshold
      _ ≤ _ := hlarge.le

end AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalReciprocalGridBoundary

namespace Wu2008DoubleSieve

open Set MeasureTheory Filter Real

open scoped BigOperators Topology Classical

noncomputable def gridCoordinates {n : ℕ} (R : ℝ) (p : Fin n → primeSlabPrimes R) : Fin n → ℝ :=
  fun i => log (p i).val / log R

noncomputable def gridDiscreteMass {n k : ℕ} (R : ℝ) (a : GridIndex n k) : ℝ :=
  ∑ p : Fin n → primeSlabPrimes R,
    if gridCoordinates R p ∈ gridCell a then primeSlabWeight R p else 0

noncomputable def gridContinuousMass {n k : ℕ} (a : GridIndex n k) : ℝ :=
  ∫ t in gridCell a, continuousDensity t

noncomputable def gridFaceCoeff {n : ℕ} (j : Fin n) (i : Fin n) : ℝ := if i = j then 1 else 0

theorem gridFaceCoeff_sum {n : ℕ} (j : Fin n) (t : Fin n → ℝ) :
    (∑ i, gridFaceCoeff j i * t i) = t j := by
  classical
  simp [gridFaceCoeff]

theorem gridClosed_missing {n k : ℕ} (a : GridIndex n k) {t : Fin n → ℝ}
    (ht : t ∈ continuousRectangle (gridLower a) (gridUpper a)) (hn : t ∉ gridCell a) :
    ∃ j : Fin n, (a j).val ≠ 0 ∧ t j = gridLower a j := by
  classical
  by_contra! h
  apply hn
  intro i hi
  have hh := ht i hi
  refine ⟨hh.1, hh.2, ?_⟩
  by_cases hz : (a i).val = 0
  · exact Or.inl hz
  · exact Or.inr (lt_of_le_of_ne hh.1 (Ne.symm (h i hz)))

theorem gridClosed_missing_subset {n k : ℕ} (a : GridIndex n k) :
    continuousRectangle (gridLower a) (gridUpper a) \ gridCell a ⊆
      ⋃ j : Fin n, continuousCube n ∩ {t | (a j).val ≠ 0 ∧ t j = gridLower a j} := by
  intro t ht
  obtain ⟨j, hj, he⟩ := gridClosed_missing a ht.1 ht.2
  exact mem_iUnion.mpr ⟨j, gridClosed_subset_cube a ht.1, hj, he⟩

theorem gridFace_null {n : ℕ} (j : Fin n) (b : ℝ) :
    volume (continuousCube n ∩ {t | t j = b}) = 0 := by
  simpa only [gridFaceCoeff_sum] using continuousHyperplane_null j (gridFaceCoeff j) b
    (by simp [gridFaceCoeff])

theorem gridCell_ae_closed {n k : ℕ} (a : GridIndex n k) :
    gridCell a =ᵐ[volume] continuousRectangle (gridLower a) (gridUpper a) := by
  apply ae_eq_set.mpr
  constructor
  · simp [Set.sdiff_eq_empty.mpr (gridCell_subset_closed a)]
  · apply measure_mono_null (gridClosed_missing_subset a)
    apply measure_iUnion_null
    intro j
    apply measure_mono_null (t := continuousCube n ∩ {t | t j = gridLower a j})
    · intro t ht; exact ⟨ht.1, ht.2.2⟩
    · exact gridFace_null j (gridLower a j)

theorem gridContinuousMass_closed {n k : ℕ} (a : GridIndex n k) :
    gridContinuousMass a = ∫ t in continuousRectangle (gridLower a) (gridUpper a), continuousDensity t :=
  setIntegral_congr_set (gridCell_ae_closed a)

theorem gridCoordinates_mem {n : ℕ} {R : ℝ} (hR : 1 < R) (p : Fin n → primeSlabPrimes R) :
    gridCoordinates R p ∈ continuousCube n := by
  intro i _
  exact primeSlab_coordinate_mem hR (p i).property

theorem gridWeight_nonneg {n : ℕ} (R : ℝ) (p : Fin n → primeSlabPrimes R) :
    0 ≤ primeSlabWeight R p := by
  apply Finset.prod_nonneg
  intro i _
  positivity

theorem gridClosedMass_eq {n k : ℕ} (R : ℝ) (a : GridIndex n k) :
    primeRectangleMass R (gridLower a) (gridUpper a) =
      ∑ p : Fin n → primeSlabPrimes R,
        if gridCoordinates R p ∈ continuousRectangle (gridLower a) (gridUpper a)
        then primeSlabWeight R p else 0 := by
  classical
  simp only [primeRectangleMass, continuousRectangle, gridCoordinates, Set.mem_pi, mem_univ,
    forall_const]

theorem gridDiscrete_le_closed {n k : ℕ} (R : ℝ) (a : GridIndex n k) :
    gridDiscreteMass R a ≤ primeRectangleMass R (gridLower a) (gridUpper a) := by
  classical
  rw [gridClosedMass_eq, gridDiscreteMass]
  apply Finset.sum_le_sum
  intro p _
  by_cases hc : gridCoordinates R p ∈ gridCell a
  · simp [hc, gridCell_subset_closed a hc]
  · simp only [ite_eq_right hc]
    split_ifs <;> first | exact le_refl 0 | exact gridWeight_nonneg R p

theorem gridDiscrete_boundary {n k : ℕ} (R : ℝ) (a : GridIndex n k) :
    primeRectangleMass R (gridLower a) (gridUpper a) - gridDiscreteMass R a ≤
      ∑ j : Fin n, primeSlabMass R (gridFaceCoeff j) (gridLower a j) 0 := by
  classical
  rw [gridClosedMass_eq, gridDiscreteMass, ← Finset.sum_sub_distrib]
  unfold primeSlabMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p _
  simp only [gridFaceCoeff_sum, abs_nonpos_iff, sub_eq_zero]
  have hn (j : Fin n) : 0 ≤ (if gridCoordinates R p j = gridLower a j then primeSlabWeight R p else 0) := by
    split_ifs <;> first | exact le_refl 0 | exact gridWeight_nonneg R p
  change (if gridCoordinates R p ∈ continuousRectangle (gridLower a) (gridUpper a) then _ else _) -
    (if gridCoordinates R p ∈ gridCell a then _ else _) ≤
      ∑ j, if gridCoordinates R p j = gridLower a j then primeSlabWeight R p else 0
  by_cases hc : gridCoordinates R p ∈ gridCell a
  · simp only [ite_eq_left hc, ite_eq_left (gridCell_subset_closed a hc), sub_self]
    exact Finset.sum_nonneg (fun j _ => hn j)
  · rw [ite_eq_right hc, sub_zero]
    split_ifs with hb
    · obtain ⟨j, _, hj⟩ := gridClosed_missing a hb hc
      have hs := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ j)
      simpa only [ite_eq_left hj] using hs
    · exact Finset.sum_nonneg (fun j _ => hn j)

theorem gridDiscrete_boundary_eventually (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ (k : ℕ) (a : GridIndex n k),
      primeRectangleMass R (gridLower a) (gridUpper a) - gridDiscreteMass R a ≤
        (n : ℝ) * 5 ^ (n - 1) * primeOrderedDiscrepancy R := by
  filter_upwards [primeSlab_eventually_uniform] with R h
  intro k a
  refine (gridDiscrete_boundary R a).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, 5 ^ (n - 1) * primeOrderedDiscrepancy R := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [mul_zero, zero_add] using h n (gridFaceCoeff j) (gridLower a j) 0
        (le_refl _) j (by simp [gridFaceCoeff])
    _ = _ := by simp [mul_assoc]

theorem gridCell_threshold (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ (k : ℕ) (a : GridIndex n k),
      |gridDiscreteMass R a - gridContinuousMass a| < ε := by
  obtain ⟨T₀, hT₀, hrect⟩ := primeRectangle_integral_threshold n (ε / 2) (by positivity)
  have he : Tendsto (fun R : ℝ => (n : ℝ) * 5 ^ (n - 1) * primeOrderedDiscrepancy R)
      atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul primeOrderedDiscrepancy_tendsto
  have he' := he.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((gridDiscrete_boundary_eventually n).and he')
  refine ⟨max T₀ T₁, hT₀.trans_le (le_max_left _ _), ?_⟩
  intro R hR k a
  have hr := (hrect R ((le_max_left _ _).trans hR) (gridLower a) (gridUpper a)
    (fun i => (gridLower_bounds a i).1) (fun i => (gridLower_bounds a i).2.1.le)
    (fun i => (gridLower_bounds a i).2.2)).2
  have hb := hT₁ R ((le_max_right _ _).trans hR)
  have hd := gridDiscrete_le_closed R a
  rw [gridContinuousMass_closed]
  have ht := abs_add_le (gridDiscreteMass R a - primeRectangleMass R (gridLower a) (gridUpper a))
    (primeRectangleMass R (gridLower a) (gridUpper a) -
      ∫ t in continuousRectangle (gridLower a) (gridUpper a), continuousDensity t)
  rw [sub_add_sub_cancel, abs_of_nonpos (sub_nonpos.mpr hd)] at ht
  linarith [hb.1 k a, hb.2]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalReciprocalGridStep

namespace Wu2008DoubleSieve

open Set MeasureTheory Real

open scoped BigOperators Classical

noncomputable def gridStep {n k : ℕ} (c : GridIndex n k → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∑ a, (gridCell a).indicator (fun _ => c a) t

noncomputable def gridPrimeSum {n k : ℕ} (R : ℝ) (c : GridIndex n k → ℝ) : ℝ :=
  ∑ p : Fin n → primeSlabPrimes R, primeSlabWeight R p * gridStep c (gridCoordinates R p)

noncomputable def gridIntegral {n k : ℕ} (c : GridIndex n k → ℝ) : ℝ :=
  ∫ t in continuousCube n, gridStep c t * continuousDensity t

theorem gridStep_measurable {n k : ℕ} (c : GridIndex n k → ℝ) : Measurable (gridStep c) := by
  apply Finset.measurable_sum
  intro a _
  exact measurable_const.indicator (gridCell_measurable a)

theorem gridStep_on_cell {n k : ℕ} (c : GridIndex n k → ℝ) (a : GridIndex n k)
    {t : Fin n → ℝ} (ht : t ∈ gridCell a) : gridStep c t = c a := by
  unfold gridStep
  rw [Finset.sum_eq_single a]
  · exact Set.indicator_of_mem ht _
  · intro b _ hba
    apply Set.indicator_of_notMem
    intro hb
    exact Set.disjoint_left.mp (gridCell_disjoint hba) hb ht
  · simp

theorem gridStep_bound {n k : ℕ} (c : GridIndex n k → ℝ) {K : ℝ}
    (hc : ∀ a, |c a| ≤ K) {t : Fin n → ℝ} (ht : t ∈ continuousCube n) : |gridStep c t| ≤ K := by
  obtain ⟨a, ha, _⟩ := gridCell_partition.mp ht
  rw [gridStep_on_cell c a ha]
  exact hc a

theorem gridStep_integrable {n k : ℕ} (c : GridIndex n k → ℝ) :
    IntegrableOn (fun t => gridStep c t * continuousDensity t) (continuousCube n) := by
  apply continuousDensity_mul_integrable (gridStep_measurable c)
    (K := ∑ a, |c a|)
  intro t ht
  rw [Real.norm_eq_abs]
  apply gridStep_bound c _ ht
  intro a
  exact Finset.single_le_sum (fun b _ => abs_nonneg (c b)) (Finset.mem_univ a)

theorem gridPrimeSum_disintegration {n k : ℕ} (R : ℝ) (c : GridIndex n k → ℝ) :
    gridPrimeSum R c = ∑ a, c a * gridDiscreteMass R a := by
  unfold gridPrimeSum gridStep gridDiscreteMass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro p _
  simp only [Set.indicator_apply]
  split_ifs <;> ring

theorem gridStep_density_eq {n k : ℕ} (c : GridIndex n k → ℝ) (t : Fin n → ℝ) :
    gridStep c t * continuousDensity t =
      ∑ a, c a * (gridCell a).indicator continuousDensity t := by
  unfold gridStep
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Set.indicator_apply]
  split_ifs <;> ring

theorem gridIntegral_disintegration {n k : ℕ} (c : GridIndex n k → ℝ) :
    gridIntegral c = ∑ a, c a * gridContinuousMass a := by
  unfold gridIntegral
  simp_rw [gridStep_density_eq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_const_mul, setIntegral_indicator (gridCell_measurable a)]
    have hs : continuousCube n ∩ gridCell a = gridCell a :=
      Set.inter_eq_right.mpr (fun _ ht => gridClosed_subset_cube a (gridCell_subset_closed a ht))
    rw [hs]
    rfl
  · intro a _
    exact ((continuousDensity_integrable n).indicator (gridCell_measurable a)).const_mul (c a)

theorem gridStep_error {n k : ℕ} (R : ℝ) (c : GridIndex n k → ℝ) {K δ : ℝ}
    (hK : 0 ≤ K) (hc : ∀ a, |c a| ≤ K)
    (hd : ∀ a : GridIndex n k, |gridDiscreteMass R a - gridContinuousMass a| ≤ δ) :
    |gridPrimeSum R c - gridIntegral c| ≤ ((k + 1 : ℝ) ^ n) * K * δ := by
  rw [gridPrimeSum_disintegration, gridIntegral_disintegration, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ a, |c a * (gridDiscreteMass R a - gridContinuousMass a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : GridIndex n k, K * δ := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul (hc a) (hd a) (abs_nonneg _) hK
    _ = _ := by simp [mul_assoc]

theorem gridStep_uniform_epsilon (n k : ℕ) (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ c : GridIndex n k → ℝ,
      (∀ a, |c a| ≤ K) → |gridPrimeSum R c - gridIntegral c| < ε := by
  let C : ℝ := (k + 1 : ℝ) ^ n
  have hC : 0 < C := by dsimp [C]; positivity
  let δ : ℝ := ε / (C * (K + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T, hT, ht⟩ := gridCell_threshold n δ hδ
  refine ⟨T, hT, ?_⟩
  intro R hR c hc
  have hbound := gridStep_error R c hK hc (fun a => (ht R hR k a).le)
  have hstrict : C * K * δ < C * (K + 1) * δ := by
    apply mul_lt_mul_of_pos_right _ hδ
    exact mul_lt_mul_of_pos_left (by linarith) hC
  have heq : C * (K + 1) * δ = ε := by
    dsimp [δ]
    exact mul_div_cancel₀ ε (ne_of_gt (mul_pos hC (by linarith)))
  exact hbound.trans_lt (hstrict.trans_eq heq)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NonunitRoughUniformCore

open Finset Real Filter LiLiuPrereqBuchstab

namespace Wu2008DoubleSieve.NonunitRoughUniform

noncomputable def count (x y : ℝ) : ℕ := ((roughNumbers x y).erase 1).card

theorem nonunit_eq_primes {x y : ℝ} (hy : 0 ≤ y) (hxy : x < y ^ 2) :
    (roughNumbers x y).erase 1 = primeNumbers x y := by
  classical
  ext n
  rw [mem_erase, rough_below_sq_iff hy hxy, mem_primeNumbers]
  constructor
  · rintro ⟨hn1, h | h⟩
    · exact False.elim (hn1 h.1)
    · exact h
  · intro h
    exact ⟨h.1.ne_one, Or.inr h⟩

theorem nonunit_empty {x y : ℝ} (hy : 1 ≤ y) (hxy : x < y) :
    (roughNumbers x y).erase 1 = ∅ := by
  rw [nonunit_eq_primes (by linarith) (by nlinarith)]
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨_, hlo, hhi⟩ := mem_primeNumbers.mp hn
  linarith

theorem count_eq_zero {x y : ℝ} (hy : 1 ≤ y) (hxy : x < y) :
    count x y = 0 := by
  simp [count, nonunit_empty hy hxy]

theorem count_le_roughCount (x y : ℝ) : count x y ≤ roughCount x y := by
  exact card_le_card (erase_subset _ _)

theorem count_le_primePi {x y : ℝ} (hy : 0 ≤ y) (hxy : x < y ^ 2) :
    (count x y : ℝ) ≤ primePi x := by
  classical
  have hsub : primeNumbers x y ⊆ (Nat.floor x).primesLE := by
    intro n hn
    obtain ⟨hp, _, hnx⟩ := mem_primeNumbers.mp hn
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hnx, hp⟩
  have hc := card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  simpa [count, nonunit_eq_primes hy hxy, primePi] using (Nat.cast_le (α := ℝ)).mpr hc

theorem exists_primePi_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : ℝ, 1 < Z ∧ ∀ x ≥ Z, primePi x ≤ (1 + ε) * x / log x := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (tendsto_primeErrorEnvelope.eventually (gt_mem_nhds hε))
  let Z := max 2 (max primeErrorStart a)
  have hZ : 1 < Z := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨Z, hZ, ?_⟩
  intro x hx
  have hx1 : 1 < x := hZ.trans_le hx
  have he := primePi_error_le (le_trans (le_max_left _ _) (le_max_right 2 _)) hx
  have heps : primeErrorEnvelope Z < ε := ha Z (le_trans (le_max_right _ _) (le_max_right 2 _))
  have hp : 0 ≤ x / log x := le_of_lt (div_pos (lt_trans zero_lt_one hx1) (log_pos hx1))
  have hb := (le_abs_self (primePi x - x / log x)).trans he
  have hh := mul_le_mul_of_nonneg_right heps.le hp
  calc
    primePi x ≤ x / log x + ε * (x / log x) := by linarith
    _ = (1 + ε) * x / log x := by ring

theorem log_ratio_ge_one {x y : ℝ} (hy : 1 < y) (hxy : y ≤ x) :
    1 ≤ log x / log y := by
  exact (one_le_div (log_pos hy)).mpr (log_le_log (by linarith) hxy)

theorem rpow_inv_log_ratio {x y : ℝ} (hy : 1 < y) (hxy : y ≤ x) :
    x ^ (1 / (log x / log y)) = y := by
  have hx : 1 < x := hy.trans_le hxy
  rw [rpow_def_of_pos (by linarith)]
  have he : log x * (1 / (log x / log y)) = log y := by
    field_simp [(log_pos hx).ne', (log_pos hy).ne']
  rw [he, exp_log (by linarith)]

theorem below_square {x y : ℝ} (hy : 1 < y) (hxy : y ≤ x)
    (hu : log x / log y ≤ (3 : ℝ) / 2) : x < y ^ 2 := by
  have hx : 0 < x := lt_of_lt_of_le (by linarith : 0 < y) hxy
  have hlog : log x ≤ (3 : ℝ) / 2 * log y := (div_le_iff₀ (log_pos hy)).mp hu
  apply (log_lt_log_iff hx (sq_pos_of_pos (by linarith))).mp
  rw [log_pow]
  norm_num
  nlinarith [log_pos hy]

theorem small_upper {ε x y : ℝ} (hε : 0 < ε) (hy : 1 < y) (hxy : y ≤ x)
    (hu : log x / log y ≤ (3 : ℝ) / 2)
    (hp : primePi x ≤ (1 + ε) * x / log x) :
    (count x y : ℝ) ≤ (buchstab (log x / log y) + ε) * x / log y := by
  have hx : 1 < x := hy.trans_le hxy
  have hly := log_pos hy
  have hlx := log_pos hx
  have hlxy := log_le_log (by linarith : 0 < y) hxy
  have hb := buchstab_eq_one_div (log_ratio_ge_one hy hxy) (by linarith : log x / log y ≤ 2)
  have hc := count_le_primePi (by linarith : 0 ≤ y) (below_square hy hxy hu)
  refine hc.trans (hp.trans ?_)
  rw [hb]
  have hid : (1 / (log x / log y) + ε) * x / log y =
      x / log x + ε * (x / log y) := by
    field_simp
  rw [hid]
  have hd : x / log x ≤ x / log y :=
    div_le_div_of_nonneg_left (by linarith) hly hlxy
  have hm := mul_le_mul_of_nonneg_left hd hε.le
  calc
    (1 + ε) * x / log x = x / log x + ε * (x / log x) := by ring
    _ ≤ x / log x + ε * (x / log y) := add_le_add le_rfl hm

end Wu2008DoubleSieve.NonunitRoughUniform

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NonunitRoughUniform

open Finset Real Filter LiLiuPrereqBuchstab

namespace Wu2008DoubleSieve.NonunitRoughUniform

theorem exists_large_upper (M : ℕ) (hM : 2 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : ℝ, 1 < Z ∧ ∀ x ≥ Z, ∀ y : ℝ, 1 < y → y ≤ x →
      (3 : ℝ) / 2 ≤ log x / log y → log x / log y ≤ M →
      (count x y : ℝ) ≤ (buchstab (log x / log y) + ε) * x / log y := by
  obtain ⟨Z, hZ, hbound⟩ := roughCount_uniform_buchstab_fixed M hM
    (u₀ := (3 : ℝ) / 2) (by norm_num) hε
  refine ⟨Z, hZ, ?_⟩
  intro x hx y hy hxy hu0 huM
  let u := log x / log y
  let B := u * buchstab u * x / log x
  have hux : 1 ≤ u := log_ratio_ge_one hy hxy
  have hx1 : 1 < x := hy.trans_le hxy
  have hly := log_pos hy
  have hlx := log_pos hx1
  obtain ⟨hB, herr⟩ := hbound x hx u ⟨hu0, huM⟩
  rw [rpow_inv_log_ratio hy hxy] at herr
  change 0 < B at hB
  change |(roughCount x y : ℝ) / B - 1| < ε at herr
  have hr : (roughCount x y : ℝ) < (1 + ε) * B := by
    apply (div_lt_iff₀ hB).mp
    have hh := lt_of_le_of_lt (le_abs_self ((roughCount x y : ℝ) / B - 1)) herr
    linarith
  have hBid : B = buchstab u * x / log y := by
    dsimp [B, u]
    field_simp
  have hBmax : B ≤ x / log y := by
    rw [hBid]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by linarith : 0 ≤ x) (buchstab_le_one hux)) hly.le
  have hc : (count x y : ℝ) ≤ (roughCount x y : ℝ) :=
    (Nat.cast_le (α := ℝ)).mpr (count_le_roughCount x y)
  calc
    (count x y : ℝ) ≤ (roughCount x y : ℝ) := hc
    _ ≤ B + ε * B := by nlinarith [hr]
    _ ≤ B + ε * (x / log y) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hBmax hε.le)
    _ = (buchstab (log x / log y) + ε) * x / log y := by rw [hBid]; ring

theorem log_ratio_le_inv {η R x y : ℝ} (hη : 0 < η) (hR : 0 < R)
    (hy : 1 < y) (hxy : y ≤ x) (hxR : x ≤ R) (hRy : R ^ η ≤ y) :
    log x / log y ≤ 1 / η := by
  have hlogx : log x ≤ log R := log_le_log (by linarith) hxR
  have hlogy := log_le_log (rpow_pos_of_pos hR η) hRy
  rw [log_rpow hR] at hlogy
  apply (div_le_div_iff₀ (log_pos hy) hη).mpr
  nlinarith

theorem uniform_upper {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ x y : ℝ,
      x ≤ (N : ℝ) → (N : ℝ) ^ η ≤ y →
      (x < y → ((roughNumbers x y).erase 1).card = 0) ∧
      (y ≤ x → (((roughNumbers x y).erase 1).card : ℝ) ≤
        (buchstab (log x / log y) + τ) * x / log y) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (max (2 : ℝ) (1 / η))
  have hM2 : 2 ≤ M := by exact_mod_cast (le_trans (le_max_left _ _) hM)
  have hMeta : 1 / η ≤ (M : ℝ) := le_trans (le_max_right _ _) hM
  obtain ⟨Zp, hZp, hp⟩ := exists_primePi_upper hτ
  obtain ⟨Zb, hZb, hb⟩ := exists_large_upper M hM2 hτ
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (max Zp Zb))
  refine ⟨max 4 T₀, le_max_left _ _, ?_⟩
  intro N hN x y hxN hyN
  have hNT : T₀ ≤ N := le_trans (le_max_right _ _) hN
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hZy : max Zp Zb ≤ y := (hT₀ N hNT).trans hyN
  have hpY : Zp ≤ y := (le_max_left _ _).trans hZy
  have hbY : Zb ≤ y := (le_max_right _ _).trans hZy
  have hy : 1 < y := hZp.trans_le hpY
  constructor
  · intro hxy
    exact count_eq_zero hy.le hxy
  · intro hxy
    change (count x y : ℝ) ≤ _
    by_cases hu : log x / log y ≤ (3 : ℝ) / 2
    · exact small_upper hτ hy hxy hu (hp x (hpY.trans hxy))
    · apply hb x (hbY.trans hxy) y hy hxy (le_of_not_ge hu)
      exact (log_ratio_le_inv hη hNpos hy hxy hxN hyN).trans hMeta

end Wu2008DoubleSieve.NonunitRoughUniform

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.InclusiveRoughUniform

open Finset Real LiLiuPrereqBuchstab

namespace Wu2008DoubleSieve.InclusiveRoughUniform

theorem rough_one (y : ℝ) : Rough y 1 := by
  intro p hp hdiv
  exact False.elim (hp.ne_one (Nat.dvd_one.mp hdiv))

theorem one_mem_roughNumbers_iff (x y : ℝ) :
    1 ∈ roughNumbers x y ↔ 1 ≤ x := by
  rw [mem_roughNumbers]
  simp only [Nat.cast_one]
  exact ⟨fun h => h.2.1, fun h => ⟨by norm_num, h, rough_one y⟩⟩

theorem card_eq_unit_add_erase (x y : ℝ) :
    (roughNumbers x y).card =
      (if 1 ≤ x then 1 else 0) + ((roughNumbers x y).erase 1).card := by
  classical
  by_cases hx : 1 ≤ x
  · rw [ite_eq_left hx]
    exact (card_erase_add_one ((one_mem_roughNumbers_iff x y).mpr hx)).symm.trans
      (Nat.add_comm _ _)
  · have hn : 1 ∉ roughNumbers x y := fun h => hx ((one_mem_roughNumbers_iff x y).mp h)
    simp only [ite_eq_right hx, zero_add, erase_eq_of_notMem hn]

theorem card_eq_unit_add_erase_real (x y : ℝ) :
    ((roughNumbers x y).card : ℝ) =
      (if 1 ≤ x then 1 else 0) + (((roughNumbers x y).erase 1).card : ℝ) := by
  exact_mod_cast card_eq_unit_add_erase x y

theorem uniform_upper {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ x y : ℝ,
      x ≤ (N : ℝ) → (N : ℝ) ^ η ≤ y →
      ((roughNumbers x y).card : ℝ) ≤
        (if 1 ≤ x then 1 else 0) +
        (if y ≤ x then (buchstab (log x / log y) + τ) * x / log y else 0) := by
  obtain ⟨T, hT, hscalar⟩ := NonunitRoughUniform.uniform_upper hη hτ
  refine ⟨T, hT, ?_⟩
  intro N hN x y hxN hyN
  obtain ⟨hempty, hupper⟩ := hscalar N hN x y hxN hyN
  rw [card_eq_unit_add_erase_real]
  apply add_le_add le_rfl
  by_cases hxy : y ≤ x
  · rw [ite_eq_left hxy]
    exact hupper hxy
  · rw [ite_eq_right hxy, hempty (lt_of_not_ge hxy)]
    norm_num

end Wu2008DoubleSieve.InclusiveRoughUniform

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.InclusiveRoughProduct

open Finset Real LiLiuPrereqBuchstab

namespace Wu2008DoubleSieve.InclusiveRoughUniform

theorem quotient_le (N D : ℕ) (hD : 0 < D) : (N : ℝ) / D ≤ N := by
  exact div_le_self (Nat.cast_nonneg N) (by exact_mod_cast hD)

theorem unit_gate_iff (N D : ℕ) (hD : 0 < D) :
    1 ≤ (N : ℝ) / D ↔ D ≤ N := by
  rw [one_le_div (by exact_mod_cast hD : (0 : ℝ) < D)]
  exact_mod_cast Iff.rfl

theorem nonunit_gate_iff (N D q : ℕ) (hD : 0 < D) :
    (q : ℝ) ≤ (N : ℝ) / D ↔ D * q ≤ N := by
  rw [le_div_iff₀ (by exact_mod_cast hD : (0 : ℝ) < D)]
  simpa only [mul_comm] using
    (show (q : ℝ) * D ≤ N ↔ q * D ≤ N by exact_mod_cast Iff.rfl)

theorem uniform_product_upper {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ D q : ℕ,
      0 < D → (N : ℝ) ^ η ≤ q →
      ((roughNumbers ((N : ℝ) / D) q).card : ℝ) ≤
        (if D ≤ N then 1 else 0) +
        (if D * q ≤ N then
          (buchstab (log ((N : ℝ) / D) / log q) + τ) * ((N : ℝ) / D) / log q
         else 0) := by
  obtain ⟨T, hT, hscalar⟩ := uniform_upper hη hτ
  refine ⟨T, hT, ?_⟩
  intro N hN D q hD hq
  have h := hscalar N hN ((N : ℝ) / D) q (quotient_le N D hD) hq
  simpa only [unit_gate_iff N D hD, nonunit_gate_iff N D q hD] using h

end Wu2008DoubleSieve.InclusiveRoughUniform

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitLegalKernel

namespace Wu2008DoubleSieve.HighNonunitLegal

open Set MeasureTheory LiLiuPrereqBuchstab

open scoped BigOperators

variable {n : ℕ}

def legal (j : Fin n) (phi : ℝ) : Set (Fin n → ℝ) :=
  {t | (∑ i, t i) + t j ≤ phi}

noncomputable def G (j : Fin n) (phi : ℝ) (t : Fin n → ℝ) : ℝ :=
  (legal j phi).indicator (fun t => buchstab ((phi - ∑ i, t i) / t j) / t j) t

theorem legal_measurable (j : Fin n) (phi : ℝ) : MeasurableSet (legal j phi) := by
  apply measurableSet_le _ measurable_const
  fun_prop

theorem G_of_legal {j : Fin n} {phi : ℝ} {t : Fin n → ℝ} (ht : t ∈ legal j phi) :
    G j phi t = buchstab ((phi - ∑ i, t i) / t j) / t j :=
  Set.indicator_of_mem ht _

theorem G_of_illegal {j : Fin n} {phi : ℝ} {t : Fin n → ℝ} (ht : t ∉ legal j phi) :
    G j phi t = 0 := Set.indicator_of_notMem ht _

theorem argument_ge_one {j : Fin n} {phi : ℝ} {t : Fin n → ℝ}
    (ht : t ∈ continuousCube n) (hl : t ∈ legal j phi) :
    1 ≤ (phi - ∑ i, t i) / t j := by
  have hj := (ht j (mem_univ j)).1
  apply (le_div_iff₀ (by linarith : 0 < t j)).2
  dsimp [legal] at hl
  linarith

theorem G_bounds (j : Fin n) (phi : ℝ) {t : Fin n → ℝ}
    (ht : t ∈ continuousCube n) : 0 ≤ G j phi t ∧ G j phi t ≤ 10 := by
  by_cases hl : t ∈ legal j phi
  · rw [G_of_legal hl]
    have hu := argument_ge_one ht hl
    have hj := (ht j (mem_univ j)).1
    constructor
    · exact div_nonneg (buchstab_nonneg hu) (by linarith)
    · apply (div_le_iff₀ (by linarith : 0 < t j)).2
      linarith [buchstab_le_one hu]
  · rw [G_of_illegal hl]
    norm_num

theorem G_measurable (j : Fin n) (phi : ℝ) : Measurable (G j phi) := by
  apply Measurable.indicator _ (legal_measurable j phi)
  exact (continuous_buchstab.measurable.comp (by fun_prop)).div (measurable_pi_apply j)

theorem G_weighted_integrable (j : Fin n) (phi : ℝ) :
    IntegrableOn (fun t => G j phi t * continuousDensity t) (continuousCube n) := by
  apply continuousDensity_mul_integrable (G_measurable j phi) (K := 10)
  intro t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (G_bounds j phi ht).1]
  exact (G_bounds j phi ht).2

def coefficients (j i : Fin n) : ℝ := 1 + if i = j then 1 else 0

theorem coefficients_sum (j : Fin n) (t : Fin n → ℝ) :
    (∑ i, coefficients j i * t i) = (∑ i, t i) + t j := by
  classical
  simp only [coefficients, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp

theorem coefficients_nonneg (j i : Fin n) : 0 ≤ coefficients j i := by
  unfold coefficients
  split_ifs <;> norm_num

theorem coefficients_l1 (j : Fin n) : (∑ i, |coefficients j i|) = (n : ℝ) + 1 := by
  simp_rw [abs_of_nonneg (coefficients_nonneg j _)]
  simp [coefficients, Finset.sum_add_distrib]

theorem coefficients_selected (j : Fin n) : 1 ≤ |coefficients j j| := by
  norm_num [coefficients]

theorem legal_slab_bounds (j : Fin n) (phi rho : ℝ) (hrho : 0 ≤ rho) :
    0 ≤ (∫ t in continuousCube n ∩ continuousBand (coefficients j) phi rho,
      continuousDensity t) ∧
    (∫ t in continuousCube n ∩ continuousBand (coefficients j) phi rho,
      continuousDensity t) ≤ (4 : ℝ) ^ (n - 1) * (20 * rho) :=
  continuousSlab_bounds j (coefficients j) phi rho (coefficients_selected j) hrho

private theorem wu681_div_small_lower {x b : ℝ} (hx : 0 ≤ x) (hb : 1 / 10 ≤ b) :
    x / b ≤ 10 * x := by
  apply (div_le_iff₀ (by linarith)).2
  nlinarith

theorem quotient_difference {x y b d T : ℝ}
    (hb : 1 / 10 ≤ b) (hd : 1 / 10 ≤ d) (hy : |y| ≤ T) :
    |x / b - y / d| ≤ 10 * |x - y| + 100 * T * |b - d| := by
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < d := by linarith
  have hT : 0 ≤ T := (abs_nonneg y).trans hy
  have he : x / b - y / d = (x - y) / b + y * (d - b) / (b * d) := by
    field_simp
    ring
  rw [he]
  have h₁ := wu681_div_small_lower (abs_nonneg (x - y)) hb
  have hprod : 1 / 100 ≤ b * d := by nlinarith
  have h₂ : |y| * |d - b| / (b * d) ≤ 100 * T * |b - d| := by
    rw [abs_sub_comm d b]
    apply (div_le_iff₀ (mul_pos hb0 hd0)).2
    have hyy := mul_le_mul_of_nonneg_right hy (abs_nonneg (b - d))
    have hh := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ 100 * T * |b - d| by positivity)
    nlinarith
  have hh := abs_add_le ((x - y) / b) (y * (d - b) / (b * d))
  rw [abs_div, abs_of_pos hb0, abs_div, abs_mul, abs_of_pos (mul_pos hb0 hd0)] at hh
  linarith only [h₁, h₂, hh]

theorem numerator_bounds {j : Fin n} {phi Phi : ℝ} {t : Fin n → ℝ}
    (hphi : phi ≤ Phi) (ht : t ∈ continuousCube n) (hl : t ∈ legal j phi) :
    0 ≤ phi - ∑ i, t i ∧ phi - ∑ i, t i ≤ Phi := by
  have hj := (ht j (mem_univ j)).1
  have hs : 0 ≤ ∑ i, t i := Finset.sum_nonneg (fun i _ => by
    have hi := (ht i (mem_univ i)).1
    linarith)
  dsimp [legal] at hl
  constructor <;> linarith

theorem sum_oscillation {t t' : Fin n → ℝ} {h : ℝ}
    (hh : ∀ i, |t i - t' i| ≤ h) :
    |(∑ i, t i) - ∑ i, t' i| ≤ (n : ℝ) * h := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |t i - t' i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, h := Finset.sum_le_sum (fun i _ => hh i)
    _ = _ := by simp

theorem G_oscillation {j : Fin n} {phi Phi h : ℝ} {t t' : Fin n → ℝ}
    (hPhi : 2 ≤ Phi) (hphi : phi ∈ Icc 2 Phi)
    (ht : t ∈ continuousCube n) (ht' : t' ∈ continuousCube n)
    (hl : t ∈ legal j phi) (hl' : t' ∈ legal j phi)
    (hh : ∀ i, |t i - t' i| ≤ h) :
    |G j phi t - G j phi t'| ≤ (100 * ((n : ℝ) + 1) + 1000 * Phi) * h := by
  have hb := (ht j (mem_univ j)).1
  have hd := (ht' j (mem_univ j)).1
  have hu := argument_ge_one ht hl
  have hv := argument_ge_one ht' hl'
  have hn := numerator_bounds hphi.2 ht' hl'
  have hnabs : |phi - ∑ i, t' i| ≤ Phi := by
    rw [abs_of_nonneg hn.1]
    exact hn.2
  have hdiff : |(phi - ∑ i, t i) - (phi - ∑ i, t' i)| =
      |(∑ i, t i) - ∑ i, t' i| := by
    rw [show (phi - ∑ i, t i) - (phi - ∑ i, t' i) =
      -((∑ i, t i) - ∑ i, t' i) by ring, abs_neg]
  have harg := quotient_difference hb hd hnabs (x := phi - ∑ i, t i)
  rw [hdiff] at harg
  have hcoord := mul_le_mul_of_nonneg_left (hh j) (show 0 ≤ 100 * Phi by linarith)
  have hs := sum_oscillation hh
  have harg' : |(phi - ∑ i, t i) / t j - (phi - ∑ i, t' i) / t' j| ≤
      10 * (n : ℝ) * h + 100 * Phi * h := by linarith
  have hw := (primeOrdered_buchstab_lipschitz hu hv).trans harg'
  have habs : |buchstab ((phi - ∑ i, t' i) / t' j)| ≤ 1 := by
    rw [abs_of_nonneg (buchstab_nonneg hv)]
    exact buchstab_le_one hv
  have hg := quotient_difference hb hd habs (x := buchstab ((phi - ∑ i, t i) / t j))
  rw [G_of_legal hl, G_of_legal hl']
  nlinarith only [hg, hw, hh j]

theorem legal_eq_affine (j : Fin n) (phi : ℝ) :
    legal j phi = {t | (∑ i, coefficients j i * t i) ≤ phi} := by
  ext t
  simp only [legal, mem_ofPred_eq, coefficients_sum]

end Wu2008DoubleSieve.HighNonunitLegal

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitLegalMass

namespace Wu2008DoubleSieve.HighNonunitLegal

open Set MeasureTheory LiLiuPrereqBuchstab

open scoped BigOperators

def D20 (a2 a3 b phi : ℝ) : Set (Fin 5 → ℝ) :=
  {t | a2 ≤ t 0 ∧ t 0 ≤ a3 ∧ a3 ≤ t 1 ∧ Monotone t ∧ t 4 ≤ b} ∩ legal 3 phi

def D21 (a3 b phi : ℝ) : Set (Fin 6 → ℝ) :=
  {t | a3 ≤ t 0 ∧ Monotone t ∧ t 5 ≤ b} ∩ legal 4 phi

noncomputable def K20 (a2 a3 b phi : ℝ) : ℝ :=
  ∫ t in D20 a2 a3 b phi, G 3 phi t * continuousDensity t

noncomputable def K21 (a3 b phi : ℝ) : ℝ :=
  ∫ t in D21 a3 b phi, G 4 phi t * continuousDensity t

theorem monotone_measurable (n : ℕ) : MeasurableSet {t : Fin n → ℝ | Monotone t} := by
  change MeasurableSet {t : Fin n → ℝ | ∀ i j, i ≤ j → t i ≤ t j}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))))

theorem D20_measurable (a2 a3 b phi : ℝ) : MeasurableSet (D20 a2 a3 b phi) := by
  unfold D20
  exact ((measurableSet_le measurable_const (measurable_pi_apply 0)).inter
    ((measurableSet_le (measurable_pi_apply 0) measurable_const).inter
    ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
    ((monotone_measurable 5).inter
    (measurableSet_le (measurable_pi_apply 4) measurable_const))))).inter (legal_measurable 3 phi)

theorem D21_measurable (a3 b phi : ℝ) : MeasurableSet (D21 a3 b phi) := by
  unfold D21
  exact ((measurableSet_le measurable_const (measurable_pi_apply 0)).inter
    ((monotone_measurable 6).inter
    (measurableSet_le (measurable_pi_apply 5) measurable_const))).inter (legal_measurable 4 phi)

theorem D20_subset_cube {a2 a3 b phi : ℝ} (ha : 1 / 10 ≤ a2) (hb : b ≤ 1 / 2) :
    D20 a2 a3 b phi ⊆ continuousCube 5 := by
  intro t ht i _
  exact ⟨ha.trans (ht.1.1.trans (ht.1.2.2.2.1 (Fin.zero_le i))),
    (ht.1.2.2.2.1 (show i ≤ 4 from Fin.le_last i)).trans (ht.1.2.2.2.2.trans hb)⟩

theorem D21_subset_cube {a3 b phi : ℝ} (ha : 1 / 10 ≤ a3) (hb : b ≤ 1 / 2) :
    D21 a3 b phi ⊆ continuousCube 6 := by
  intro t ht i _
  exact ⟨ha.trans (ht.1.1.trans (ht.1.2.1 (Fin.zero_le i))),
    (ht.1.2.1 (show i ≤ 5 from Fin.le_last i)).trans (ht.1.2.2.trans hb)⟩

theorem weighted_integrable_on {n : ℕ} (j : Fin n) (phi : ℝ) {s : Set (Fin n → ℝ)}
    (hs : s ⊆ continuousCube n) :
    IntegrableOn (fun t => G j phi t * continuousDensity t) s :=
  (G_weighted_integrable j phi).mono_set hs

theorem integral_bounds {n : ℕ} (j : Fin n) (phi : ℝ) {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) (hsub : s ⊆ continuousCube n) :
    0 ≤ (∫ t in s, G j phi t * continuousDensity t) ∧
    (∫ t in s, G j phi t * continuousDensity t) ≤ 10 * (4 : ℝ) ^ n := by
  constructor
  · apply setIntegral_nonneg hs
    intro t ht
    exact mul_nonneg (G_bounds j phi (hsub ht)).1 (continuousDensity_nonneg (hsub ht))
  · calc
      _ ≤ ∫ t in s, 10 * continuousDensity t := by
        apply setIntegral_mono_on (weighted_integrable_on j phi hsub)
          (((continuousDensity_integrable n).mono_set hsub).const_mul 10) hs
        intro t ht
        exact mul_le_mul_of_nonneg_right (G_bounds j phi (hsub ht)).2
          (continuousDensity_nonneg (hsub ht))
      _ ≤ ∫ t in continuousCube n, 10 * continuousDensity t := by
        apply setIntegral_mono_set ((continuousDensity_integrable n).const_mul 10) _
          (Filter.Eventually.of_forall hsub)
        filter_upwards [ae_restrict_mem (continuousCube_measurable n)] with t ht
        exact mul_nonneg (by norm_num) (continuousDensity_nonneg ht)
      _ = 10 * (∫ t in continuousCube n, continuousDensity t) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (continuousCube_integral_bounds n).2 (by norm_num)

theorem K20_bounds {a2 a3 b : ℝ} (ha : 1 / 10 ≤ a2) (hb : b ≤ 1 / 2) (phi : ℝ) :
    0 ≤ K20 a2 a3 b phi ∧ K20 a2 a3 b phi ≤ 10 * (4 : ℝ) ^ 5 :=
  integral_bounds 3 phi (D20_measurable a2 a3 b phi) (D20_subset_cube ha hb)

theorem K21_bounds {a3 b : ℝ} (ha : 1 / 10 ≤ a3) (hb : b ≤ 1 / 2) (phi : ℝ) :
    0 ≤ K21 a3 b phi ∧ K21 a3 b phi ≤ 10 * (4 : ℝ) ^ 6 :=
  integral_bounds 4 phi (D21_measurable a3 b phi) (D21_subset_cube ha hb)

end Wu2008DoubleSieve.HighNonunitLegal

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitAffineDomains

namespace Wu2008DoubleSieve.HighNonunitLegal

open Set MeasureTheory

open scoped BigOperators Classical

abbrev AffineRow (n : ℕ) := Fin (n + 1) ⊕ (Bool ⊕ Bool)

noncomputable def affineC (n : ℕ) : AffineRow n → Fin (n + 2) → ℝ
  | .inl k => fun i => gridFaceCoeff k.castSucc i - gridFaceCoeff k.succ i
  | .inr (.inl false) => fun i => -gridFaceCoeff 0 i
  | .inr (.inl true) => gridFaceCoeff 0
  | .inr (.inr false) => fun i => -gridFaceCoeff 1 i
  | .inr (.inr true) => gridFaceCoeff (Fin.last (n + 1))

def affineGamma (n : ℕ) (lower firstUpper secondLower upper : ℝ) : AffineRow n → ℝ
  | .inl _ => 0
  | .inr (.inl false) => -lower
  | .inr (.inl true) => firstUpper
  | .inr (.inr false) => -secondLower
  | .inr (.inr true) => upper

theorem affineC_adjacent (n : ℕ) (k : Fin (n + 1)) (t : Fin (n + 2) → ℝ) :
    (∑ i, affineC n (.inl k) i * t i) = t k.castSucc - t k.succ := by
  simp only [affineC, sub_mul, Finset.sum_sub_distrib, gridFaceCoeff_sum]

theorem affineC_nonzero (n : ℕ) (q : AffineRow n) :
    ∃ i, 1 ≤ |affineC n q i| := by
  cases q with
  | inl k =>
    refine ⟨k.castSucc, ?_⟩
    have h : k.castSucc ≠ k.succ := by
      intro he
      have hv := congrArg Fin.val he
      exact Nat.ne_add_one k.val hv
    simp [affineC, gridFaceCoeff, h]
  | inr q =>
    cases q with
    | inl b => cases b <;> exact ⟨0, by simp [affineC, gridFaceCoeff]⟩
    | inr b =>
      cases b
      · exact ⟨1, by simp [affineC, gridFaceCoeff]⟩
      · exact ⟨Fin.last (n + 1), by simp [affineC, gridFaceCoeff]⟩

theorem affine_iff (n : ℕ) (lower firstUpper secondLower upper : ℝ)
    (t : Fin (n + 2) → ℝ) :
    (∀ q, (∑ i, affineC n q i * t i) ≤ affineGamma n lower firstUpper secondLower upper q) ↔
      lower ≤ t 0 ∧ t 0 ≤ firstUpper ∧ secondLower ≤ t 1 ∧
        Monotone t ∧ t (Fin.last (n + 1)) ≤ upper := by
  have he : (∀ q : Bool ⊕ Bool, (∑ i, affineC n (.inr q) i * t i) ≤
      affineGamma n lower firstUpper secondLower upper (.inr q)) ↔
      (lower ≤ t 0 ∧ t 0 ≤ firstUpper) ∧
        (secondLower ≤ t 1 ∧ t (Fin.last (n + 1)) ≤ upper) := by
    simp [Sum.forall, Bool.forall_bool, affineC, affineGamma,
      Finset.sum_neg_distrib, gridFaceCoeff_sum]
  rw [Sum.forall, he]
  simp only [affineGamma, affineC_adjacent, sub_nonpos, ← Fin.monotone_iff_le_succ]
  tauto

noncomputable abbrev C20 := affineC 3

noncomputable abbrev C21 := affineC 4

abbrev gamma20 (a2 a3 b : ℝ) := affineGamma 3 a2 a3 a3 b

abbrev gamma21 (a3 b : ℝ) := affineGamma 4 a3 b a3 b

theorem C20_nonzero (q : AffineRow 3) : ∃ i, 1 ≤ |C20 q i| := affineC_nonzero 3 q

theorem C21_nonzero (q : AffineRow 4) : ∃ i, 1 ≤ |C21 q i| := affineC_nonzero 4 q

theorem D20_eq_closed_affine (a2 a3 b phi : ℝ) :
    D20 a2 a3 b phi = {t | ∀ q, (∑ i, C20 q i * t i) ≤ gamma20 a2 a3 b q} ∩
      legal 3 phi := by
  ext t
  simp only [D20, mem_inter_iff, mem_ofPred_eq, C20, gamma20, affine_iff]
  rfl

theorem D21_redundant_endpoints (a3 b : ℝ) (t : Fin 6 → ℝ) :
    (a3 ≤ t 0 ∧ Monotone t ∧ t 5 ≤ b) ↔
      a3 ≤ t 0 ∧ t 0 ≤ b ∧ a3 ≤ t 1 ∧ Monotone t ∧ t 5 ≤ b := by
  constructor
  · rintro ⟨hl, hm, hu⟩
    exact ⟨hl, (hm (Fin.zero_le 5)).trans hu,
      hl.trans (hm (Fin.zero_le 1)), hm, hu⟩
  · rintro ⟨hl, _, _, hm, hu⟩
    exact ⟨hl, hm, hu⟩

theorem D21_eq_closed_affine (a3 b phi : ℝ) :
    D21 a3 b phi = {t | ∀ q, (∑ i, C21 q i * t i) ≤ gamma21 a3 b q} ∩
      legal 4 phi := by
  ext t
  simp only [D21, mem_inter_iff, mem_ofPred_eq, C21, gamma21, affine_iff]
  exact and_congr (D21_redundant_endpoints a3 b t) Iff.rfl

theorem closed_affine_measurable {n : ℕ} {Q : Type*} [Countable Q]
    (C : Q → Fin n → ℝ) (gamma : Q → ℝ) :
    MeasurableSet {t : Fin n → ℝ | ∀ q, (∑ i, C q i * t i) ≤ gamma q} := by
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  apply measurableSet_le _ measurable_const
  fun_prop

end Wu2008DoubleSieve.HighNonunitLegal

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitClosedMaskMass

namespace Wu2008DoubleSieve.HighNonunitLegal

open Set MeasureTheory

open scoped BigOperators Classical

noncomputable local instance (priority := high) affineDomainsDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

noncomputable def closedPrimeK20 (R a2 a3 b phi : ℝ) : ℝ :=
  ∑ f : Fin 5 → primeSlabPrimes R, if gridCoordinates R f ∈ D20 a2 a3 b phi then
    primeSlabWeight R f * G 3 phi (gridCoordinates R f) else 0

noncomputable def closedPrimeK21 (R a3 b phi : ℝ) : ℝ :=
  ∑ f : Fin 6 → primeSlabPrimes R, if gridCoordinates R f ∈ D21 a3 b phi then
    primeSlabWeight R f * G 4 phi (gridCoordinates R f) else 0

private theorem wu893_closed_atom {n : ℕ} (j : Fin n) (phi w : ℝ)
    (t : Fin n → ℝ) (P : Prop) :
    (if P ∧ t ∈ legal j phi then w * G j phi t else 0) =
      w * (if P then G j phi t else 0) := by
  by_cases hp : P <;> by_cases hl : t ∈ legal j phi <;>
    simp [hp, hl, G_of_illegal]

theorem closedPrimeK20_literal (R a2 a3 b phi : ℝ) :
    closedPrimeK20 R a2 a3 b phi =
      ∑ f : Fin 5 → primeSlabPrimes R, primeSlabWeight R f *
        (if ∀ q, (∑ i, C20 q i * gridCoordinates R f i) ≤ gamma20 a2 a3 b q
         then G 3 phi (gridCoordinates R f) else 0) := by
  unfold closedPrimeK20
  rw [D20_eq_closed_affine]
  apply Finset.sum_congr rfl
  intro f _
  simpa only [mem_inter_iff, mem_ofPred_eq] using
    (wu893_closed_atom 3 phi (primeSlabWeight R f) (gridCoordinates R f)
      (∀ q, (∑ i, C20 q i * gridCoordinates R f i) ≤ gamma20 a2 a3 b q))

theorem closedPrimeK21_literal (R a3 b phi : ℝ) :
    closedPrimeK21 R a3 b phi =
      ∑ f : Fin 6 → primeSlabPrimes R, primeSlabWeight R f *
        (if ∀ q, (∑ i, C21 q i * gridCoordinates R f i) ≤ gamma21 a3 b q
         then G 4 phi (gridCoordinates R f) else 0) := by
  unfold closedPrimeK21
  rw [D21_eq_closed_affine]
  apply Finset.sum_congr rfl
  intro f _
  simpa only [mem_inter_iff, mem_ofPred_eq] using
    (wu893_closed_atom 4 phi (primeSlabWeight R f) (gridCoordinates R f)
      (∀ q, (∑ i, C21 q i * gridCoordinates R f i) ≤ gamma21 a3 b q))

private theorem wu893_closed_indicator {n : ℕ} (j : Fin n) (phi : ℝ)
    (s : Set (Fin n → ℝ)) (t : Fin n → ℝ) :
    (s ∩ legal j phi).indicator (fun t => G j phi t * continuousDensity t) t =
      (if t ∈ s then G j phi t else 0) * continuousDensity t := by
  by_cases hs : t ∈ s <;> by_cases hl : t ∈ legal j phi <;>
    simp [Set.indicator, hs, hl, G_of_illegal]

private theorem wu893_integral_closed_mask {n : ℕ} (j : Fin n) (phi : ℝ)
    (s : Set (Fin n → ℝ)) (hs : MeasurableSet s)
    (hsub : s ∩ legal j phi ⊆ continuousCube n) :
    (∫ t in s ∩ legal j phi, G j phi t * continuousDensity t) =
      ∫ t in continuousCube n, (if t ∈ s then G j phi t else 0) * continuousDensity t := by
  have h := setIntegral_indicator (μ := volume) (s := continuousCube n)
    (f := fun t => G j phi t * continuousDensity t) (hs.inter (legal_measurable j phi))
  rw [inter_eq_right.mpr hsub] at h
  simpa only [wu893_closed_indicator] using h.symm

theorem K20_closed_mask_literal {a2 a3 b : ℝ} (ha : 1 / 10 ≤ a2) (hb : b ≤ 1 / 2)
    (phi : ℝ) :
    K20 a2 a3 b phi = ∫ t in continuousCube 5,
      (if ∀ q, (∑ i, C20 q i * t i) ≤ gamma20 a2 a3 b q then G 3 phi t else 0) *
        continuousDensity t := by
  have hsub := D20_subset_cube (a3 := a3) (phi := phi) ha hb
  rw [D20_eq_closed_affine] at hsub
  unfold K20
  rw [D20_eq_closed_affine]
  simpa only [mem_ofPred_eq] using
    wu893_integral_closed_mask 3 phi _ (closed_affine_measurable C20 (gamma20 a2 a3 b)) hsub

theorem K21_closed_mask_literal {a3 b : ℝ} (ha : 1 / 10 ≤ a3) (hb : b ≤ 1 / 2)
    (phi : ℝ) :
    K21 a3 b phi = ∫ t in continuousCube 6,
      (if ∀ q, (∑ i, C21 q i * t i) ≤ gamma21 a3 b q then G 4 phi t else 0) *
        continuousDensity t := by
  have hsub := D21_subset_cube (phi := phi) ha hb
  rw [D21_eq_closed_affine] at hsub
  unfold K21
  rw [D21_eq_closed_affine]
  simpa only [mem_ofPred_eq] using
    wu893_integral_closed_mask 4 phi _ (closed_affine_measurable C21 (gamma21 a3 b)) hsub

end Wu2008DoubleSieve.HighNonunitLegal

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeContinuousKernel

namespace Wu2008DoubleSieve.FourPrimeContinuous

open Set MeasureTheory

open scoped BigOperators

abbrev Point := Fin 4 → ℝ

def CompactParameters (b c e f : ℝ) : Prop :=
  1 / 10 ≤ b ∧ b ≤ c ∧ c ≤ e ∧ e ≤ f ∧ f ≤ 1 / 2

def D16 (c e : ℝ) : Set Point :=
  {t | c ≤ t 0 ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2 ∧ t 2 ≤ t 3 ∧ t 3 ≤ e}

def D17 (c e f : ℝ) : Set Point :=
  {t | c ≤ t 0 ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2 ∧ t 2 ≤ e ∧ e ≤ t 3 ∧ t 3 ≤ f}

def D18 (c e f : ℝ) : Set Point :=
  {t | c ≤ t 0 ∧ t 0 ≤ t 1 ∧ t 1 ≤ e ∧ e ≤ t 2 ∧ t 2 ≤ t 3 ∧ t 3 ≤ f}

def D19 (b c e f : ℝ) : Set Point :=
  {t | b ≤ t 0 ∧ t 0 ≤ c ∧ c ≤ e ∧ e ≤ t 1 ∧ t 1 ≤ t 2 ∧ t 2 ≤ t 3 ∧ t 3 ≤ f}

noncomputable abbrev G (phi : ℝ) : Point → ℝ := HighNonunitLegal.G 2 phi

theorem D16_closed (c e : ℝ) : IsClosed (D16 c e) := by
  unfold D16
  simp only [ofPred_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_le <;> fun_prop

theorem D16_measurable (c e : ℝ) : MeasurableSet (D16 c e) :=
  (D16_closed c e).measurableSet

private theorem wu984_ordered_point_mem_continuousCube {t : Point}
    (hlo : (1 / 10 : ℝ) ≤ t 0) (h01 : t 0 ≤ t 1) (h12 : t 1 ≤ t 2)
    (h23 : t 2 ≤ t 3) (hhi : t 3 ≤ (1 / 2 : ℝ)) : t ∈ continuousCube 4 := by
  intro i _
  fin_cases i
  · change 1 / 10 ≤ t 0 ∧ t 0 ≤ 1 / 2
    exact ⟨hlo, h01.trans (h12.trans (h23.trans hhi))⟩
  · change 1 / 10 ≤ t 1 ∧ t 1 ≤ 1 / 2
    exact ⟨hlo.trans h01, h12.trans (h23.trans hhi)⟩
  · change 1 / 10 ≤ t 2 ∧ t 2 ≤ 1 / 2
    exact ⟨hlo.trans (h01.trans h12), h23.trans hhi⟩
  · change 1 / 10 ≤ t 3 ∧ t 3 ≤ 1 / 2
    exact ⟨hlo.trans (h01.trans (h12.trans h23)), hhi⟩

theorem D16_subset_cube {b c e f : ℝ} (hp : CompactParameters b c e f) :
    D16 c e ⊆ continuousCube 4 := by
  intro t ht
  rcases hp with ⟨hb, hbc, hce, hef, hf⟩
  rcases ht with ⟨h0, h1, h2, h3, h4⟩
  exact wu984_ordered_point_mem_continuousCube
    (hb.trans (hbc.trans h0)) h1 h2 h3 (h4.trans (hef.trans hf))

noncomputable def K16 (c e phi : ℝ) : ℝ :=
  ∫ t in D16 c e, G phi t * continuousDensity t

theorem K16_bounds {b c e f : ℝ} (hp : CompactParameters b c e f) (phi : ℝ) :
    0 ≤ K16 c e phi ∧ K16 c e phi ≤ 10 * (4 : ℝ) ^ 4 :=
  HighNonunitLegal.integral_bounds 2 phi (D16_measurable c e) (D16_subset_cube hp)

theorem D17_closed (c e f : ℝ) : IsClosed (D17 c e f) := by
  unfold D17
  simp only [ofPred_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_le <;> fun_prop

theorem D17_measurable (c e f : ℝ) : MeasurableSet (D17 c e f) :=
  (D17_closed c e f).measurableSet

theorem D17_subset_cube {b c e f : ℝ} (hp : CompactParameters b c e f) :
    D17 c e f ⊆ continuousCube 4 := by
  intro t ht
  rcases hp with ⟨hb, hbc, hce, hef, hf⟩
  rcases ht with ⟨h0, h1, h2, h3, h4, h5⟩
  exact wu984_ordered_point_mem_continuousCube
    (hb.trans (hbc.trans h0)) h1 h2 (h3.trans h4) (h5.trans hf)

noncomputable def K17 (c e f phi : ℝ) : ℝ :=
  ∫ t in D17 c e f, G phi t * continuousDensity t

theorem K17_bounds {b c e f : ℝ} (hp : CompactParameters b c e f) (phi : ℝ) :
    0 ≤ K17 c e f phi ∧ K17 c e f phi ≤ 10 * (4 : ℝ) ^ 4 :=
  HighNonunitLegal.integral_bounds 2 phi (D17_measurable c e f) (D17_subset_cube hp)

theorem D18_closed (c e f : ℝ) : IsClosed (D18 c e f) := by
  unfold D18
  simp only [ofPred_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_le <;> fun_prop

theorem D18_measurable (c e f : ℝ) : MeasurableSet (D18 c e f) :=
  (D18_closed c e f).measurableSet

theorem D18_subset_cube {b c e f : ℝ} (hp : CompactParameters b c e f) :
    D18 c e f ⊆ continuousCube 4 := by
  intro t ht
  rcases hp with ⟨hb, hbc, hce, hef, hf⟩
  rcases ht with ⟨h0, h1, h2, h3, h4, h5⟩
  exact wu984_ordered_point_mem_continuousCube
    (hb.trans (hbc.trans h0)) h1 (h2.trans h3) h4 (h5.trans hf)

noncomputable def K18 (c e f phi : ℝ) : ℝ :=
  ∫ t in D18 c e f, G phi t * continuousDensity t

theorem K18_bounds {b c e f : ℝ} (hp : CompactParameters b c e f) (phi : ℝ) :
    0 ≤ K18 c e f phi ∧ K18 c e f phi ≤ 10 * (4 : ℝ) ^ 4 :=
  HighNonunitLegal.integral_bounds 2 phi (D18_measurable c e f) (D18_subset_cube hp)

theorem D19_closed (b c e f : ℝ) : IsClosed (D19 b c e f) := by
  unfold D19
  simp only [ofPred_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_le <;> fun_prop

theorem D19_measurable (b c e f : ℝ) : MeasurableSet (D19 b c e f) :=
  (D19_closed b c e f).measurableSet

theorem D19_subset_cube {b c e f : ℝ} (hp : CompactParameters b c e f) :
    D19 b c e f ⊆ continuousCube 4 := by
  intro t ht
  rcases hp with ⟨hb, hbc, hce, hef, hf⟩
  rcases ht with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact wu984_ordered_point_mem_continuousCube
    (hb.trans h0) (h1.trans (h2.trans h3)) h4 h5 (h6.trans hf)

noncomputable def K19 (b c e f phi : ℝ) : ℝ :=
  ∫ t in D19 b c e f, G phi t * continuousDensity t

theorem K19_bounds {b c e f : ℝ} (hp : CompactParameters b c e f) (phi : ℝ) :
    0 ≤ K19 b c e f phi ∧ K19 b c e f phi ≤ 10 * (4 : ℝ) ^ 4 :=
  HighNonunitLegal.integral_bounds 2 phi (D19_measurable b c e f) (D19_subset_cube hp)

end Wu2008DoubleSieve.FourPrimeContinuous

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKCleanScale

noncomputable section

open Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem kClean_aux_scale_rpow_le {Cscale x ε : ℝ}
    (hC : 1 ≤ Cscale) (hx : Cscale ≤ x) (hε : 0 < ε) :
    (Cscale * x) ^ (ε / 2) ≤ x ^ ε := by
  have hx0 : 0 ≤ x := by linarith
  calc
    _ ≤ (x * x) ^ (ε / 2) := Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hx hx0) (by positivity)
    _ = x ^ ε := by
      rw [Real.mul_rpow hx0 hx0, ← Real.rpow_add (by linarith : 0 < x)]
      congr 1
      ring

theorem kClean_eventually_tau_le (k : ℕ) {Cscale δ : ℝ}
    (hC : 1 ≤ Cscale) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ Cscale * x →
      (fouvryTau k n : ℝ) ≤ x ^ δ := by
  obtain ⟨C, hC0, hbound⟩ :=
    fouvryTau_le_const_rpow (k := k + 1) (by omega)
      (show 0 < δ / 2 by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show 0 < δ / 2 by linarith)).eventually_ge_atTop
      (C * Cscale ^ (δ / 2))] with x hx hconst
  intro n hn hnx
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ (fouvryTau (k + 1) n : ℝ) := by exact_mod_cast fouvryTau_le_succ k n
    _ ≤ C * (n : ℝ) ^ (δ / 2) := hbound n hn
    _ ≤ C * (Cscale * x) ^ (δ / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hnx (by linarith)) hC0.le
    _ = (C * Cscale ^ (δ / 2)) * x ^ (δ / 2) := by
      rw [Real.mul_rpow (by linarith : 0 ≤ Cscale) hx0.le, mul_assoc]
    _ ≤ x ^ (δ / 2) * x ^ (δ / 2) :=
      mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hx0.le _)
    _ = x ^ δ := by rw [← Real.rpow_add hx0]; congr 1; ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
