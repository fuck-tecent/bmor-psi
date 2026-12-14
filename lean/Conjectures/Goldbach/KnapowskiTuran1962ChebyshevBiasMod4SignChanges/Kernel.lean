import Conjectures.Goldbach.KnapowskiTuran1962ChebyshevBiasMod4SignChanges.Zeros

/-!
Adapted from Pedro Bessa's Littlewood sign changes proof in open-math-agents,
proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean at
5ae6bc7d9f7b5f37d71c45f3ae45f00c32ac5bd5. Copyright Guillaume Baud and
Left to Solve contributors. SPDX-License-Identifier: Apache-2.0.
Split into modules and adapted to version 4.36.0 and the frozen statement.
See the Apache License, Version 2.0 in the repository root.
-/

open Complex Real Filter Finset MeasureTheory Topology
open scoped ComplexConjugate

namespace GoldbachChebyshevModFour

open scoped FourierTransform

/- Part 4A: Fejér kernel and Fourier inversion -/

noncomputable def fejerKernel (T v : ℝ) : ℝ :=
  if v = 0 then T / (2 * Real.pi) else (1 - Real.cos (T * v)) / (Real.pi * T * v ^ 2)

lemma fejerKernel_nonneg {T : ℝ} (hT : 0 < T) (v : ℝ) : 0 ≤ fejerKernel T v := by
  unfold fejerKernel
  split_ifs with hv
  · positivity
  · exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)

lemma fejerKernel_even (T v : ℝ) : fejerKernel T (-v) = fejerKernel T v := by
  unfold fejerKernel
  by_cases hv : v = 0
  · simp [hv]
  · simp [hv, Real.cos_neg]

lemma fejerKernel_le_const {T : ℝ} (hT : 0 < T) (v : ℝ) :
    fejerKernel T v ≤ T / (2 * Real.pi) := by
  unfold fejerKernel
  split_ifs with hv
  · exact le_rfl
  · have hsin_sq : 1 - Real.cos (T * v) = 2 * (Real.sin (T * v / 2)) ^ 2 := by
      have h1 := Real.cos_two_mul' (T * v / 2)
      have h2 := Real.sin_sq_add_cos_sq (T * v / 2)
      have h3 : 2 * (T * v / 2) = T * v := by ring
      rw [h3] at h1
      linarith
    have hsin_le : (Real.sin (T * v / 2)) ^ 2 ≤ (T * v / 2) ^ 2 := by
      have h := Real.abs_sin_le_abs (x := T * v / 2)
      nlinarith [sq_abs (Real.sin (T * v / 2)), sq_abs (T * v / 2), abs_nonneg (Real.sin (T * v / 2))]
    have hnum : 1 - Real.cos (T * v) ≤ T ^ 2 * v ^ 2 / 2 := by
      rw [hsin_sq]; nlinarith
    have hden : 0 < Real.pi * T * v ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith [Real.pi_pos]

lemma fejerKernel_le_inv_sq {T : ℝ} (hT : 0 < T) {v : ℝ} (hv : v ≠ 0) :
    fejerKernel T v ≤ 2 / (Real.pi * T * v ^ 2) := by
  unfold fejerKernel
  rw [if_neg hv]
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (T * v)]) (by positivity)

lemma measurable_fejerKernel (T : ℝ) : Measurable (fejerKernel T) := by
  unfold fejerKernel
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))).div
      (measurable_const.mul (measurable_id.pow_const 2)))

lemma integrable_fejerKernel {T : ℝ} (hT : 0 < T) : Integrable (fejerKernel T) := by
  let Ck : ℝ := T / Real.pi + 4 / (Real.pi * T)
  have hdom : Integrable (fun v : ℝ ↦ Ck * (1 + v ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul Ck
  refine hdom.mono' (measurable_fejerKernel T).aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (fejerKernel_nonneg hT v)]
  have h1v : 0 < 1 + v ^ 2 := by positivity
  by_cases hv : |v| ≤ 1
  · have hv2 : 1 + v ^ 2 ≤ 2 := by
      have : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
      linarith
    have hinv : (1 : ℝ) / 2 ≤ (1 + v ^ 2)⁻¹ := by
      rw [one_div]; exact (inv_le_inv₀ zero_lt_two h1v).mpr hv2
    calc fejerKernel T v
        ≤ T / (2 * Real.pi) := fejerKernel_le_const hT v
      _ = (T / Real.pi) * (1 / 2) := by ring
      _ ≤ (T / Real.pi) * (1 + v ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ Ck * (1 + v ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [Ck]; linarith [show (0 : ℝ) ≤ 4 / (Real.pi * T) by positivity]
  · push Not at hv
    have hvne : v ≠ 0 := by intro h; simp [h] at hv; linarith
    have hv2 : 1 + v ^ 2 ≤ 2 * v ^ 2 := by nlinarith [sq_abs v]
    have hinv : (2 * v ^ 2)⁻¹ ≤ (1 + v ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) h1v).mpr hv2
    calc fejerKernel T v
        ≤ 2 / (Real.pi * T * v ^ 2) := fejerKernel_le_inv_sq hT hvne
      _ = (4 / (Real.pi * T)) * (2 * v ^ 2)⁻¹ := by field_simp; ring
      _ ≤ (4 / (Real.pi * T)) * (1 + v ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ Ck * (1 + v ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [Ck]; linarith [show (0 : ℝ) ≤ T / Real.pi by positivity]

lemma integral_tent_cos_eq {T : ℝ} (hT : 0 < T) (v : ℝ) :
    ∫ t in (0 : ℝ)..T, (1 - t / T) * Real.cos (t * v) = Real.pi * fejerKernel T v := by
  by_cases hv : v = 0
  · subst hv
    simp only [mul_zero, Real.cos_zero, mul_one, fejerKernel, ↓reduceIte]
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / (2 * T)) (1 - t / T) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * T)) (2 * t / (2 * T)) t := by
        simpa using (hasDerivAt_pow 2 t).div_const (2 * T)
      have hsub := h1.fun_sub h2
      have hTne : T ≠ 0 := hT.ne'
      have heq : (1 : ℝ) - 2 * t / (2 * T) = 1 - t / T := by field_simp
      rwa [heq] at hsub
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) 0 T)]
    have hTne : T ≠ 0 := hT.ne'
    field_simp
    ring
  · unfold fejerKernel
    rw [if_neg hv]
    let G : ℝ → ℝ := fun x ↦ (1 - x / T) * Real.sin (x * v) / v - Real.cos (x * v) / (T * v ^ 2)
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt G ((1 - t / T) * Real.cos (t * v)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x / T) (-(1 / T)) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const T)
        simpa using h
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (x * v)) (Real.cos (t * v) * v) t := by
        have hm : HasDerivAt (fun x : ℝ ↦ x * v) v t := by simpa using (hasDerivAt_id t).mul_const v
        exact (Real.hasDerivAt_sin (t * v)).comp t hm
      have h3 : HasDerivAt (fun x : ℝ ↦ Real.cos (x * v)) (-Real.sin (t * v) * v) t := by
        have hm : HasDerivAt (fun x : ℝ ↦ x * v) v t := by simpa using (hasDerivAt_id t).mul_const v
        exact (Real.hasDerivAt_cos (t * v)).comp t hm
      have hprod := ((h1.fun_mul h2).div_const v).fun_sub (h3.div_const (T * v ^ 2))
      have hTne : T ≠ 0 := hT.ne'
      have heq : (-(1 / T) * Real.sin (t * v) + (1 - t / T) * (Real.cos (t * v) * v)) / v -
          -Real.sin (t * v) * v / (T * v ^ 2) = (1 - t / T) * Real.cos (t * v) := by
        field_simp
        ring
      rwa [heq] at hprod
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) 0 T)]
    dsimp [G]
    have hTT : 1 - T / T = 0 := by rw [div_self hT.ne', sub_self]
    rw [hTT]
    simp only [zero_mul, zero_div, zero_sub, Real.sin_zero, Real.cos_zero]
    have hTne : T ≠ 0 := hT.ne'
    field_simp
    ring

lemma integral_tent_exp_eq_fejerKernel {T : ℝ} (hT : 0 < T) (v : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
      (fejerKernel T v : ℂ) := by
  have hint_neg : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I))
      volume (-T) 0 := Continuous.intervalIntegrable (by fun_prop) (-T) 0
  have hint_pos : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I))
      volume 0 T := Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  have hneg_eq :
      ∫ t in (-T)..0, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
        ∫ t in (0 : ℝ)..T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
      (fun t : ℝ ↦ ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I))
    simp only [neg_zero, abs_neg, Complex.ofReal_neg, neg_mul] at hcomp
    convert hcomp.symm using 2
    ext t
    ring_nf
  rw [hneg_eq, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 T) hint_pos]
  have hcongr :
      ∫ t in (0 : ℝ)..T,
        (((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I) +
          ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I)) =
      (2 : ℂ) * (((∫ t in (0 : ℝ)..T, (1 - t / T) * Real.cos (t * v)) : ℝ) : ℂ) := by
    have h1 : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I) +
          ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
        (2 : ℂ) * (((1 - t / T) * Real.cos (t * v) : ℝ) : ℂ) := by
      intro t ht
      rw [Set.uIcc_of_le hT.le] at ht
      rw [abs_of_nonneg ht.1]
      have hcos : Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I) +
          Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) = 2 * (Real.cos (t * v) : ℂ) := by
        have ha : (t : ℂ) * (v : ℂ) * Complex.I = ((t * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have hb : -(t : ℂ) * (v : ℂ) * Complex.I = ((-(t * v) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
          Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
        ring
      rw [Complex.ofReal_mul]
      linear_combination ((1 - t / T : ℝ) : ℂ) * hcos
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  rw [hcongr, integral_tent_cos_eq hT v]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

set_option maxHeartbeats 800000 in
lemma integral_fejerKernel_exp_eq_tent {T : ℝ} (hT : 0 < T) (γ : ℝ) :
    ∫ v : ℝ, Complex.exp ((γ : ℂ) * (v : ℂ) * Complex.I) * (fejerKernel T v : ℂ) =
      ((max (1 - |γ| / T) 0 : ℝ) : ℂ) := by
  let tentFn : ℝ → ℂ := fun w ↦ ((max (1 - |2 * Real.pi * w| / T) 0 : ℝ) : ℂ)
  have htent_cont : Continuous tentFn := by dsimp [tentFn]; fun_prop
  have htent_supp : HasCompactSupport tentFn := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T / (2 * Real.pi)) (b := T / (2 * Real.pi)))
    intro w hw
    rw [Function.mem_support] at hw
    have hpos : 0 < 1 - |2 * Real.pi * w| / T := by
      by_contra hle
      push Not at hle
      apply hw
      dsimp [tentFn]
      rw [max_eq_right hle, Complex.ofReal_zero]
    have habs : |2 * Real.pi * w| < T := by
      have : |2 * Real.pi * w| / T < 1 := by linarith
      exact (div_lt_one hT).mp this
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs
    have hw_abs : |w| < T / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
      linarith
    rw [neg_div]
    exact ⟨by linarith [(abs_lt.mp hw_abs).1], by linarith [(abs_lt.mp hw_abs).2]⟩
  have htent_int : Integrable tentFn := htent_cont.integrable_of_hasCompactSupport htent_supp
  have hF_eq : 𝓕 tentFn = fun v : ℝ ↦ (fejerKernel T v : ℂ) := by
    ext v
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    have hscale :
        ∫ w : ℝ, Complex.exp (↑(-2 * Real.pi * w * v) * Complex.I) * tentFn w =
          (2 * Real.pi)⁻¹ •
            ∫ t : ℝ, Complex.exp (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ) := by
      have h := Measure.integral_comp_mul_left
        (fun t : ℝ ↦ Complex.exp (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ))
        (2 * Real.pi)
      rw [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))] at h
      convert h using 2
      ext w
      dsimp [tentFn]
      congr 1
      push_cast
      ring_nf
    rw [hscale, Complex.real_smul]
    have hzero : ∀ t : ℝ, t ∉ Set.Ioc (-T) T →
        Complex.exp (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ) = 0 := by
      intro t ht
      have habs : T ≤ |t| := by
        by_contra hlt
        push Not at hlt
        exact ht ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
      have hle : 1 - |t| / T ≤ 0 := by
        have : 1 ≤ |t| / T := (one_le_div hT).mpr habs
        linarith
      rw [max_eq_right hle, Complex.ofReal_zero, mul_zero]
    have hind : ∫ t : ℝ, Complex.exp (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ) =
        ∫ t in Set.Ioc (-T) T,
          Complex.exp (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1
      ext t
      by_cases ht : t ∈ Set.Ioc (-T) T
      · simp only [Set.indicator_of_mem ht]
      · simp only [Set.indicator_of_notMem ht]
        exact hzero t ht
    rw [hind, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hcongr :
        ∫ t in (-T)..T, Complex.exp (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ) =
        ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ((-v : ℝ) : ℂ) * Complex.I) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
      have habs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
      have hnn : 0 ≤ 1 - |t| / T := sub_nonneg.mpr ((div_le_one hT).mpr habs)
      dsimp only
      rw [max_eq_left hnn, mul_comm]
      congr 1
      push_cast
      ring_nf
    rw [hcongr]
    have hfe := integral_tent_exp_eq_fejerKernel hT (-v)
    rw [fejerKernel_even] at hfe
    convert hfe using 1
    push_cast
    ring
  have hF_int : Integrable (𝓕 tentFn) := by
    rw [hF_eq]
    exact (integrable_fejerKernel hT).ofReal
  have hinv := congr_fun (htent_cont.fourierInv_fourier_eq htent_int hF_int) (γ / (2 * Real.pi))
  rw [hF_eq, Real.fourierInv_eq'] at hinv
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : 2 * Real.pi * (γ / (2 * Real.pi)) = γ := mul_div_cancel₀ γ hpi
  convert hinv using 1
  · apply MeasureTheory.integral_congr_ae
    filter_upwards [] with v
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    have hmul : 2 * Real.pi * (γ / (2 * Real.pi) * v) = γ * v := by field_simp
    rw [hmul]
    push_cast
    ring
  · dsimp [tentFn]
    rw [harg]

lemma integral_fejerKernel_eq_one {T : ℝ} (hT : 0 < T) :
    ∫ v : ℝ, fejerKernel T v = 1 := by
  have h := integral_fejerKernel_exp_eq_tent hT 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, abs_zero, zero_div,
    sub_zero, max_eq_left zero_le_one, Complex.ofReal_one] at h
  have hre := congr_arg Complex.re h
  have hc := Complex.ofRealCLM.integral_comp_comm (integrable_fejerKernel hT)
  change (∫ v : ℝ, Complex.ofRealCLM (fejerKernel T v)).re = (1 : ℂ).re at hre
  rw [hc] at hre
  simpa using hre

lemma fejerKernel_tail_le {T : ℝ} (hT : 0 < T) {x : ℝ} (hx : 0 < x) :
    ∫ v in Set.Ici x, fejerKernel T v ≤ 2 / (Real.pi * T * x) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hint_rpow : IntegrableOn (fun v : ℝ ↦ (2 / (Real.pi * T)) * v ^ (-2 : ℝ)) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx).const_mul (2 / (Real.pi * T))
  have hle : ∫ v in Set.Ioi x, fejerKernel T v ≤
      ∫ v in Set.Ioi x, (2 / (Real.pi * T)) * v ^ (-2 : ℝ) := by
    apply MeasureTheory.setIntegral_mono_on (integrable_fejerKernel hT).integrableOn hint_rpow
      measurableSet_Ioi
    intro v hv
    have hvpos : 0 < v := hx.trans hv
    calc fejerKernel T v
        ≤ 2 / (Real.pi * T * v ^ 2) := fejerKernel_le_inv_sq hT hvpos.ne'
      _ = (2 / (Real.pi * T)) * v ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hvpos.le,
            Real.rpow_natCast]
          ring
  refine hle.trans (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx]
  have hx1 : x ^ ((-2 : ℝ) + 1) = x⁻¹ := by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  rw [hx1]
  field_simp
  ring

/- Part 4B: Mellin differentiation & Laplace transform in `u` -/

noncomputable def g_u (u : ℝ) : ℝ :=
  u * J_sum ⌊Real.exp u⌋₊ * Real.exp (-u / 2)

lemma measurable_g_u : Measurable g_u := by
  unfold g_u
  have hJ : Measurable (fun u : ℝ ↦ J_sum ⌊Real.exp u⌋₊) :=
    (Measurable.of_discrete (f := J_sum)).comp
      (Nat.measurable_floor.comp Real.continuous_exp.measurable)
  exact (measurable_id.mul hJ).mul
    (Real.continuous_exp.measurable.comp (measurable_id.neg.div_const 2))

lemma measurable_J_sum_floor : Measurable (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp
    ((Measurable.of_discrete (f := J_sum)).comp Nat.measurable_floor)

lemma integrableOn_mellin_log_J
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) := by
  let δ : ℝ := (s.re - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let σ' : ℝ := s.re - δ
  have hσ' : 1 / 2 < σ' := by dsimp [σ', δ]; linarith
  obtain ⟨B, hBpos, hB⟩ := exists_bound_log_pow_mul_rpow_neg 1 hδ
  have hint' := (hℓ_int (σ' : ℂ) (by simpa using hσ')).norm.const_mul B
  refine hint'.mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t : ℂ) * (J_sum ⌊t⌋₊ : ℂ))
        (volume.restrict (Set.Ioi 1)) :=
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul
        measurable_J_sum_floor).aestronglyMeasurable
    exact hm1.mul (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hnorm_s : ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]; simp
    have hnorm_σ' : ‖(t : ℂ) ^ (-((σ' : ℂ) + 1))‖ = t ^ (-(σ' + 1)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]; simp
    have hlogB : Real.log t * t ^ (-δ) ≤ B := by
      simpa [pow_one] using hB t ht.le
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
      hnorm_s, hnorm_σ']
    have hrpow : t ^ (-(s.re + 1)) = t ^ (-δ) * t ^ (-(σ' + 1)) := by
      rw [← Real.rpow_add ht0]
      congr 1; dsimp [σ']; ring
    rw [hrpow]
    have : Real.log t * ‖(J_sum ⌊t⌋₊ : ℂ)‖ * (t ^ (-δ) * t ^ (-(σ' + 1))) =
        (Real.log t * t ^ (-δ)) * (‖(J_sum ⌊t⌋₊ : ℂ)‖ * t ^ (-(σ' + 1))) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hlogB (by positivity)

lemma deriv_ℓ_eq
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → Complex.exp (ℓ s) = L₄ s)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    deriv ℓ s = deriv L₄ s / L₄ s := by
  have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hnhds : {z : ℂ | 1 / 2 < z.re} ∈ 𝓝 s := hopen.mem_nhds hs
  have hdℓ : HasDerivAt ℓ (deriv ℓ s) s := (hℓ_diff.differentiableAt hnhds).hasDerivAt
  have hdexp : HasDerivAt (fun z ↦ Complex.exp (ℓ z)) (Complex.exp (ℓ s) * deriv ℓ s) s :=
    (Complex.hasDerivAt_exp (ℓ s)).comp s hdℓ
  have heq : (fun z ↦ Complex.exp (ℓ z)) =ᶠ[𝓝 s] L₄ := by
    filter_upwards [hnhds] with z hz
    exact hℓ_exp z hz
  have hdL : HasDerivAt (fun z ↦ Complex.exp (ℓ z)) (deriv L₄ s) s :=
    (differentiable_L₄ s).hasDerivAt.congr_of_eventuallyEq heq
  have huniq : Complex.exp (ℓ s) * deriv ℓ s = deriv L₄ s := hdexp.unique hdL
  rw [hℓ_exp s hs] at huniq
  exact eq_div_of_mul_eq (hzf s hs) (by rw [mul_comm]; exact huniq)

lemma phi_eq_mellin_log
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → Complex.exp (ℓ s) = L₄ s)
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    (hℓ_eq : ∀ s : ℂ, 1 / 2 < s.re →
      ℓ s / s = ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    -(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2 =
      ∫ t : ℝ in Set.Ioi (1 : ℝ), (Real.log t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hnhds : {z : ℂ | 1 / 2 < z.re} ∈ 𝓝 s := hopen.mem_nhds hs
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  -- Derivative of LHS `z ↦ ℓ z / z` at `s`
  have hd_lhs : HasDerivAt (fun z ↦ ℓ z / z) ((deriv ℓ s) / s - ℓ s / s ^ 2) s := by
    have hdℓ := (hℓ_diff.differentiableAt hnhds).hasDerivAt
    have hdiv := hdℓ.fun_div (hasDerivAt_id s) hs0
    simp only [id_eq] at hdiv
    have heq : (deriv ℓ s * s - ℓ s * 1) / s ^ 2 = deriv ℓ s / s - ℓ s / s ^ 2 := by
      field_simp
    rwa [heq] at hdiv
  -- Derivative of RHS `z ↦ ∫ t in Ioi 1, J_sum ⌊t⌋₊ * t ^ (-(z + 1))` at `s`
  let r : ℝ := (s.re - 1 / 2) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let σ₀ : ℝ := s.re - r
  have hσ₀ : 1 / 2 < σ₀ := by dsimp [σ₀, r]; linarith
  have hd_rhs :
      HasDerivAt
        (fun z : ℂ ↦ ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))
        (∫ t : ℝ in Set.Ioi (1 : ℝ), -((Real.log t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))) s := by
    have hball_mem : Metric.ball s r ∈ 𝓝 s := Metric.ball_mem_nhds s hr
    have hF_meas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable
        (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) (volume.restrict (Set.Ioi 1)) :=
      Filter.Eventually.of_forall fun z ↦
        measurable_J_sum_floor.aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi (-(z + 1)))
    have hF_int : IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) :=
      hℓ_int s hs
    have hF'_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ -((Real.log t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))))
        (volume.restrict (Set.Ioi 1)) :=
      (((Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul
        measurable_J_sum_floor).aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))).neg
    have hbound_int : IntegrableOn
        (fun t : ℝ ↦ ‖(Real.log t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-((σ₀ : ℂ) + 1))‖)
        (Set.Ioi 1) := (integrableOn_mellin_log_J hℓ_int (by simpa using hσ₀)).norm
    have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s r,
        ‖-((Real.log t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))‖ ≤
          ‖(Real.log t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-((σ₀ : ℂ) + 1))‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hre_ge : σ₀ ≤ z.re := by
        have hdist : |z.re - s.re| < r :=
          lt_of_le_of_lt (Complex.abs_re_le_norm (z - s)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
        dsimp [σ₀]; linarith [(abs_lt.mp hdist).1]
      rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (by positivity)
    have hdiff : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s r,
        HasDerivAt (fun w : ℂ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1)))
          (-((Real.log t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have ht0 : 0 < t := zero_lt_one.trans ht
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hpow : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (-(w + 1)))
          ((t : ℂ) ^ (-(z + 1)) * Complex.log (t : ℂ) * (-1)) z := by
        have h1 : HasDerivAt (fun w : ℂ ↦ -(w + 1)) (-1 : ℂ) z := by
          simpa using ((hasDerivAt_id z).fun_add (hasDerivAt_const z (1 : ℂ))).fun_neg
        exact h1.const_cpow (Or.inl ht_ne)
      have hmul := hpow.const_mul (J_sum ⌊t⌋₊ : ℂ)
      have heq : (J_sum ⌊t⌋₊ : ℂ) * ((t : ℂ) ^ (-(z + 1)) * Complex.log (t : ℂ) * (-1)) =
          -((Real.log t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
        rw [← Complex.ofReal_log ht0.le]
        ring
      rwa [heq] at hmul
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) hball_mem hF_meas hF_int
      hF'_meas hbound hbound_int hdiff).2
  have heq_nhds : (fun z : ℂ ↦ ℓ z / z) =ᶠ[𝓝 s]
      fun z : ℂ ↦ ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
    filter_upwards [hnhds] with z hz
    exact hℓ_eq z hz
  have huniq := (hd_lhs.congr_of_eventuallyEq heq_nhds.symm).unique hd_rhs
  rw [MeasureTheory.integral_neg, deriv_ℓ_eq hzf ℓ hℓ_diff hℓ_exp hs] at huniq
  have hneg := congr_arg Neg.neg huniq
  simpa [sub_eq_add_neg, neg_add, neg_neg, add_comm, neg_div] using hneg

lemma real_exp_image_Ioi_zero : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Real.one_lt_exp_iff.mpr hu
  · intro ht
    exact ⟨Real.log t, Real.log_pos ht, Real.exp_log (zero_lt_one.trans ht)⟩

lemma integrableOn_g_u_exp
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    IntegrableOn
      (fun u : ℝ ↦ (g_u u : ℂ) * Complex.exp (-((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)))
      (Set.Ioi 0) := by
  let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 / 2 < s.re := by simp [s]; linarith
  have hint_t := integrableOn_mellin_log_J hℓ_int hs
  rw [← real_exp_image_Ioi_zero] at hint_t
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn] at hint_t
  refine hint_t.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, Real.log_exp]
  have hexp_cpow : ((Real.exp u : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (u : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
    ring_nf
  rw [hexp_cpow]
  dsimp [g_u, s]
  push_cast
  have hcomb : Complex.exp (u : ℂ) * Complex.exp (-(1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I + 1) * (u : ℂ)) =
      Complex.exp (-(u : ℂ) / 2) * Complex.exp (-((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  linear_combination (u : ℂ) * (J_sum ⌊Real.exp u⌋₊ : ℂ) * hcomb

lemma phi_eq_laplace_g_u
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → Complex.exp (ℓ s) = L₄ s)
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    (hℓ_eq : ∀ s : ℂ, 1 / 2 < s.re →
      ℓ s / s = ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I;
    -(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2 =
      ∫ u in Set.Ioi 0, (g_u u : ℂ) * Complex.exp (-((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) := by
  intro s
  have hs : 1 / 2 < s.re := by simp [s]; linarith
  rw [phi_eq_mellin_log hzf ℓ hℓ_diff hℓ_exp hℓ_int hℓ_eq hs, ← real_exp_image_Ioi_zero,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, Real.log_exp]
  have hexp_cpow : ((Real.exp u : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (u : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
    ring_nf
  rw [hexp_cpow]
  dsimp [g_u, s]
  push_cast
  have hcomb : Complex.exp (u : ℂ) * Complex.exp (-(1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I + 1) * (u : ℂ)) =
      Complex.exp (-(u : ℂ) / 2) * Complex.exp (-((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  linear_combination (u : ℂ) * (J_sum ⌊Real.exp u⌋₊ : ℂ) * hcomb

/- Part 4C: Fubini identity and uniform time-side lower bound -/

lemma fubini_fejer_phi
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → Complex.exp (ℓ s) = L₄ s)
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    (hℓ_eq : ∀ s : ℂ, 1 / 2 < s.re →
      ℓ s / s = ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T,
        (let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I;
        ((1 - |t| / T : ℝ) : ℂ) * (-(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2) *
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
      ∫ u in Set.Ioi 0,
        (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ) := by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  -- Replace Φ(s) with Laplace integral of g_u
  have hsub :
      ∫ t in Set.Ioc (-T) T,
        (let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I;
        ((1 - |t| / T : ℝ) : ℂ) * (-(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2) *
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
      ∫ t in Set.Ioc (-T) T, ∫ u in Set.Ioi 0,
        ((1 - |t| / T : ℝ) : ℂ) * (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) *
          Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    dsimp only
    rw [phi_eq_laplace_g_u hzf ℓ hℓ_diff hℓ_exp hℓ_int hℓ_eq hε t]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hexp : Complex.exp (-((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) *
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
        (Real.exp (-ε * u) : ℂ) * Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
      rw [show (Real.exp (-ε * u) : ℂ) = Complex.exp (-(ε : ℂ) * (u : ℂ)) by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    linear_combination ((1 - |t| / T : ℝ) : ℂ) * (g_u u : ℂ) * hexp
  rw [hsub]
  -- Check joint integrability on Ioc (-T) T ×ˢ Ioi 0
  have hint_u : IntegrableOn (fun u : ℝ ↦ |g_u u| * Real.exp (-ε * u)) (Set.Ioi (0 : ℝ)) := by
    have h : IntegrableOn
        (fun u : ℝ ↦ ‖(g_u u : ℂ) * Complex.exp (-((ε : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * (u : ℂ))‖)
        (Set.Ioi (0 : ℝ)) := (integrableOn_g_u_exp hℓ_int hε 0).norm
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp [mul_comm]
  have hint_t : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc (-T) T) :=
    integrableOn_const (by simp)
  have hprod_bound : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (|g_u p.2| * Real.exp (-ε * p.2)))
      ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    Integrable.mul_prod hint_t hint_u
  have hjoint_meas : Measurable (fun p : ℝ × ℝ ↦
      ((1 - |p.1| / T : ℝ) : ℂ) * (g_u p.2 : ℂ) * (Real.exp (-ε * p.2) : ℂ) *
        Complex.exp ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ ((1 - |p.1| / T : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (measurable_const.sub ((continuous_abs.measurable.comp measurable_fst).div_const T))
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ (g_u p.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_g_u.comp measurable_snd)
    have hm3 : Measurable (fun p : ℝ × ℝ ↦ (Real.exp (-ε * p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
    have hm4 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I)) := by
      have : Measurable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I) :=
        ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
          (Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_snd))).mul
          measurable_const
      exact Complex.continuous_exp.measurable.comp this
    exact ((hm1.mul hm2).mul hm3).mul hm4
  have hjoint_int : Integrable (Function.uncurry fun t u : ℝ ↦
      ((1 - |t| / T : ℝ) : ℂ) * (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) *
        Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I))
      ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine hprod_bound.mono' hjoint_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))),
        p.1 ∈ Set.Ioc (-T) T :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    dsimp [Function.uncurry]
    have habs_t : |p.1| ≤ T := abs_le.mpr ⟨hp.1.le, hp.2⟩
    have htent_le : |1 - |p.1| / T| ≤ 1 := by
      have h1 : 0 ≤ |p.1| / T := by positivity
      have h2 : |p.1| / T ≤ 1 := (div_le_one hT).mpr habs_t
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hexp_norm : ‖Complex.exp ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show (p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I =
        ((p.1 * (x - p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_mul, hexp_norm, mul_one, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) htent_le
  rw [MeasureTheory.integral_integral_swap hjoint_int, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hpull :
      ∫ t in Set.Ioc (-T) T,
        ((1 - |t| / T : ℝ) : ℂ) * (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) *
          Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) =
      (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) *
        ∫ t in (-T)..T,
          ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    ring
  rw [hpull]
  have hfe := integral_tent_exp_eq_fejerKernel hT (x - u)
  linear_combination (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) * hfe

lemma time_side_lower_bound
    {ε_sign C : ℝ} (hε : ε_sign = 1 ∨ ε_sign = -1) (hC : 0 < C)
    (hbound : ∀ᶠ n : ℕ in Filter.atTop, -C * (Real.sqrt n / Real.log n) ≤ ε_sign * J_sum n)
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    {T : ℝ} (hT : 0 < T) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ ε : ℝ, 0 < ε →
      -(C + 1 / 5) ≤
        ε_sign * (∫ u in Set.Ioi 0,
          (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)).re := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hbound
  let u₀ : ℝ := max (Real.log ((N₀ : ℝ) + 2)) (max 3 (10 * C + 2))
  have hu₀_ge3 : 3 ≤ u₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hu₀_pos : 0 < u₀ := by linarith
  -- For u ≥ u₀, ε_sign * g_u u ≥ -(C + 1/10)
  have htail_ge : ∀ u : ℝ, u₀ ≤ u → -(C + 1 / 10) ≤ ε_sign * g_u u := by
    intro u hu
    have hu3 : 3 ≤ u := hu₀_ge3.trans hu
    have huC : 10 * C + 2 ≤ u := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hu
    have huN : Real.log ((N₀ : ℝ) + 2) ≤ u := (le_max_left _ _).trans hu
    have hexp_geN : (N₀ : ℝ) + 2 ≤ Real.exp u := by
      have h1 := Real.exp_le_exp.mpr huN
      rwa [Real.exp_log (by positivity : (0 : ℝ) < (N₀ : ℝ) + 2)] at h1
    let n : ℕ := ⌊Real.exp u⌋₊
    have hn_ge : N₀ ≤ n := by
      have h1 : (N₀ : ℝ) + 1 ≤ (n : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Real.exp u)
        linarith
      exact_mod_cast (show (N₀ : ℝ) ≤ (n : ℝ) by linarith)
    have hn_le : (n : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
    have hn_gt_sub : Real.exp u - 1 < (n : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.exp u)
      linarith
    have hexp_sub : Real.exp (u - 1) ≤ Real.exp u - 1 := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp (u - 1) ≥ 2 := by
        have h1 : (u - 1) + 1 ≤ Real.exp (u - 1) := Real.add_one_le_exp (u - 1)
        linarith
      have h3 : 2 * Real.exp (u - 1) ≤ Real.exp u := by
        rw [show Real.exp u = Real.exp 1 * Real.exp (u - 1) by
          rw [← Real.exp_add]; congr 1; ring]
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith [Real.exp_pos (u - 1)]
      linarith
    have hn_ge_exp : Real.exp (u - 1) ≤ (n : ℝ) := hexp_sub.trans hn_gt_sub.le
    have hlog_ge : u - 1 ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (Real.exp_pos (u - 1)) hn_ge_exp
      rwa [Real.log_exp] at h1
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.exp (u / 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos (u / 2)).le]
      apply Real.sqrt_le_sqrt
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by ring]
      exact hn_le
    have hJ : -C * (Real.sqrt n / Real.log n) ≤ ε_sign * J_sum n := hN₀ n hn_ge
    have hg_eq : ε_sign * g_u u = u * Real.exp (-u / 2) * (ε_sign * J_sum n) := by
      dsimp [g_u, n]; ring
    rw [hg_eq]
    have hmul := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ u * Real.exp (-u / 2))
    have hprod_le : u * Real.exp (-u / 2) * (Real.sqrt n / Real.log n) ≤ 1 + 1 / (10 * C) := by
      have h1 : Real.exp (-u / 2) * Real.sqrt n ≤ 1 := by
        calc Real.exp (-u / 2) * Real.sqrt n
            ≤ Real.exp (-u / 2) * Real.exp (u / 2) :=
              mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, show -u / 2 + u / 2 = 0 by ring, Real.exp_zero]
      have h2 : u / Real.log n ≤ u / (u - 1) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hlog_ge
      have h3 : u / (u - 1) ≤ 1 + 1 / (10 * C) := by
        rw [div_le_iff₀ (by linarith : 0 < u - 1)]
        have : (1 + 1 / (10 * C)) * (u - 1) = u - 1 + (u - 1) / (10 * C) := by ring
        rw [this]
        have : 1 ≤ (u - 1) / (10 * C) := (one_le_div (by positivity)).mpr (by linarith)
        linarith
      calc u * Real.exp (-u / 2) * (Real.sqrt n / Real.log n)
          = (u / Real.log n) * (Real.exp (-u / 2) * Real.sqrt n) := by ring
        _ ≤ (u / Real.log n) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = u / Real.log n := mul_one _
        _ ≤ 1 + 1 / (10 * C) := h2.trans h3
    calc -(C + 1 / 10)
        = -C * (1 + 1 / (10 * C)) := by field_simp
      _ ≤ -C * (u * Real.exp (-u / 2) * (Real.sqrt n / Real.log n)) := by nlinarith
      _ = u * Real.exp (-u / 2) * (-C * (Real.sqrt n / Real.log n)) := by ring
      _ ≤ u * Real.exp (-u / 2) * (ε_sign * J_sum n) := hmul
  -- On (0, u₀), |g_u u| ≤ M₀
  let M₀ : ℝ := u₀ * Real.exp u₀
  have hM₀_pos : 0 < M₀ := by positivity
  have hhead_le : ∀ u : ℝ, u ∈ Set.Ioc 0 u₀ → |g_u u| ≤ M₀ := by
    intro u hu
    dsimp [g_u]
    rw [abs_mul, abs_mul, abs_of_pos hu.1, abs_of_pos (Real.exp_pos _)]
    have h1 : |J_sum ⌊Real.exp u⌋₊| ≤ Real.exp u :=
      (abs_J_sum_le _).trans (Nat.floor_le (Real.exp_pos u).le)
    have h2 : Real.exp u ≤ Real.exp u₀ := Real.exp_le_exp.mpr hu.2
    have h3 : Real.exp (-u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
    calc u * |J_sum ⌊Real.exp u⌋₊| * Real.exp (-u / 2)
        ≤ u₀ * Real.exp u₀ * 1 := by
          apply mul_le_mul _ h3 (Real.exp_pos _).le (by positivity)
          exact mul_le_mul hu.2 (h1.trans h2) (abs_nonneg _) hu₀_pos.le
      _ = M₀ := mul_one _
  -- Choose X₀ large enough that head error ≤ 1/10
  let X₀ : ℝ := u₀ + Real.sqrt (20 * u₀ * M₀ / (Real.pi * T)) + 1
  refine ⟨X₀, fun x hx ε hε_pos ↦ ?_⟩
  -- Real part equals real integral
  have hint_c : IntegrableOn
      (fun u : ℝ ↦ (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ))
      (Set.Ioi 0) := by
    have hbase := (integrableOn_g_u_exp hℓ_int hε_pos 0).norm.const_mul (T / (2 * Real.pi))
    refine hbase.mono' ?_ ?_
    · exact (((Complex.continuous_ofReal.measurable.comp measurable_g_u).mul
        (Complex.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))).mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_fejerKernel T).comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (fejerKernel_nonneg hT _), Complex.norm_exp,
        Complex.ofReal_zero, zero_mul, add_zero, neg_mul, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hfk := fejerKernel_le_const hT (x - u)
      calc |g_u u| * Real.exp (-(ε * u)) * fejerKernel T (x - u)
          ≤ |g_u u| * Real.exp (-(ε * u)) * (T / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hfk (by positivity)
        _ = T / (2 * Real.pi) * (|g_u u| * Real.exp (-(ε * u))) := by ring
  have hint_r : IntegrableOn
      (fun u : ℝ ↦ g_u u * Real.exp (-ε * u) * fejerKernel T (x - u)) (Set.Ioi 0) := by
    have hre : IntegrableOn
        (fun u : ℝ ↦ Complex.reCLM ((g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)))
        (Set.Ioi 0) := Complex.reCLM.integrable_comp hint_c
    refine hre.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hre_eq :
      (∫ u in Set.Ioi 0, (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)).re =
        ∫ u in Set.Ioi 0, g_u u * Real.exp (-ε * u) * fejerKernel T (x - u) := by
    have h := (Complex.reCLM.integral_comp_comm hint_c).symm
    refine h.trans (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  rw [hre_eq, ← MeasureTheory.integral_const_mul]
  -- Split Ioi 0 = Ioc 0 u₀ ∪ Ioi u₀
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 u₀ ∪ Set.Ioi u₀ :=
    (Set.Ioc_union_Ioi_eq_Ioi hu₀_pos.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) u₀) (Set.Ioi u₀) := Set.Ioc_disjoint_Ioi_same
  have hint_s : IntegrableOn (fun u : ℝ ↦ ε_sign * (g_u u * Real.exp (-ε * u) * fejerKernel T (x - u)))
      (Set.Ioi 0) := hint_r.const_mul ε_sign
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    (hint_s.mono_set (Set.Ioc_subset_Ioi_self))
    (hint_s.mono_set (Set.Ioi_subset_Ioi hu₀_pos.le))]
  -- Bound head integral ≥ -1/10
  have hhead_bound : -(1 / 10 : ℝ) ≤
      ∫ u in Set.Ioc 0 u₀, ε_sign * (g_u u * Real.exp (-ε * u) * fejerKernel T (x - u)) := by
    have hxu : Real.sqrt (20 * u₀ * M₀ / (Real.pi * T)) + 1 ≤ x - u₀ := by dsimp [X₀] at hx; linarith
    have hxu_pos : 0 < x - u₀ := by linarith [Real.sqrt_nonneg (20 * u₀ * M₀ / (Real.pi * T))]
    have hfk_bd : ∀ u ∈ Set.Ioc 0 u₀, fejerKernel T (x - u) ≤ 2 / (Real.pi * T * (x - u₀) ^ 2) := by
      intro u hu
      have hge : x - u₀ ≤ x - u := by linarith [hu.2]
      have hpos : 0 < x - u := hxu_pos.trans_le hge
      calc fejerKernel T (x - u)
          ≤ 2 / (Real.pi * T * (x - u) ^ 2) := fejerKernel_le_inv_sq hT hpos.ne'
        _ ≤ 2 / (Real.pi * T * (x - u₀) ^ 2) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxu_pos.le hge 2) (by positivity)
    have hpt : ∀ u ∈ Set.Ioc 0 u₀,
        -(M₀ * (2 / (Real.pi * T * (x - u₀) ^ 2))) ≤
          ε_sign * (g_u u * Real.exp (-ε * u) * fejerKernel T (x - u)) := by
      intro u hu
      have hε1 : |ε_sign| = 1 := by rcases hε with rfl | rfl <;> norm_num
      have habs : |ε_sign * (g_u u * Real.exp (-ε * u) * fejerKernel T (x - u))| ≤
          M₀ * (2 / (Real.pi * T * (x - u₀) ^ 2)) := by
        rw [abs_mul, hε1, one_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (fejerKernel_nonneg hT _)]
        have hexp1 : Real.exp (-ε * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
        calc |g_u u| * Real.exp (-ε * u) * fejerKernel T (x - u)
            ≤ M₀ * 1 * (2 / (Real.pi * T * (x - u₀) ^ 2)) := by
              apply mul_le_mul _ (hfk_bd u hu) (fejerKernel_nonneg hT _) (by positivity)
              exact mul_le_mul (hhead_le u hu) hexp1 (Real.exp_pos _).le hM₀_pos.le
          _ = M₀ * (2 / (Real.pi * T * (x - u₀) ^ 2)) := by ring
      linarith [(abs_le.mp habs).1]
    have hmono := MeasureTheory.setIntegral_mono_on
      (integrableOn_const (by simp : volume (Set.Ioc (0 : ℝ) u₀) ≠ ⊤))
      (hint_s.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hpt
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hu₀_pos.le, sub_zero,
      smul_eq_mul] at hmono
    have hsq : 20 * u₀ * M₀ / (Real.pi * T) ≤ (x - u₀) ^ 2 := by
      have h1 : Real.sqrt (20 * u₀ * M₀ / (Real.pi * T)) ≤ x - u₀ := by linarith
      calc 20 * u₀ * M₀ / (Real.pi * T)
          = (Real.sqrt (20 * u₀ * M₀ / (Real.pi * T))) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ (x - u₀) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hsmall : u₀ * (M₀ * (2 / (Real.pi * T * (x - u₀) ^ 2))) ≤ 1 / 10 := by
      have : u₀ * (M₀ * (2 / (Real.pi * T * (x - u₀) ^ 2))) =
          (2 * u₀ * M₀) / (Real.pi * T * (x - u₀) ^ 2) := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10)]
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.pi * T)
      rw [mul_div_cancel₀ _ (by positivity : Real.pi * T ≠ 0)] at hmul
      linarith
    linarith
  -- Bound tail integral ≥ -(C + 1/10)
  have htail_bound : -(C + 1 / 10) ≤
      ∫ u in Set.Ioi u₀, ε_sign * (g_u u * Real.exp (-ε * u) * fejerKernel T (x - u)) := by
    have hshift : Integrable (fun u : ℝ ↦ fejerKernel T (x - u)) := by
      have h1 : Integrable (fun u : ℝ ↦ fejerKernel T (u - x)) :=
        (integrable_fejerKernel hT).comp_sub_right x
      refine h1.congr (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [← fejerKernel_even T (u - x)]
      congr 1; ring
    have hfk_int : IntegrableOn (fun u : ℝ ↦ -(C + 1 / 10) * fejerKernel T (x - u)) (Set.Ioi u₀) :=
      (hshift.const_mul (-(C + 1 / 10))).integrableOn
    have hpt : ∀ u ∈ Set.Ioi u₀,
        -(C + 1 / 10) * fejerKernel T (x - u) ≤
          ε_sign * (g_u u * Real.exp (-ε * u) * fejerKernel T (x - u)) := by
      intro u hu
      have hu_gt : u₀ < u := hu
      have hg := htail_ge u hu_gt.le
      have hexp_pos : 0 < Real.exp (-ε * u) := Real.exp_pos _
      have hexp_le1 : Real.exp (-ε * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hprod : -(C + 1 / 10) ≤ (ε_sign * g_u u) * Real.exp (-ε * u) := by
        calc -(C + 1 / 10)
            ≤ -(C + 1 / 10) * Real.exp (-ε * u) := by nlinarith
          _ ≤ (ε_sign * g_u u) * Real.exp (-ε * u) :=
              mul_le_mul_of_nonneg_right hg hexp_pos.le
      calc -(C + 1 / 10) * fejerKernel T (x - u)
          ≤ ((ε_sign * g_u u) * Real.exp (-ε * u)) * fejerKernel T (x - u) :=
            mul_le_mul_of_nonneg_right hprod (fejerKernel_nonneg hT _)
        _ = ε_sign * (g_u u * Real.exp (-ε * u) * fejerKernel T (x - u)) := by ring
    have hmono := MeasureTheory.setIntegral_mono_on hfk_int
      (hint_s.mono_set (Set.Ioi_subset_Ioi hu₀_pos.le)) measurableSet_Ioi hpt
    rw [MeasureTheory.integral_const_mul] at hmono
    have hfk_le1 : ∫ u in Set.Ioi u₀, fejerKernel T (x - u) ≤ 1 := by
      have hle_all : ∫ u in Set.Ioi u₀, fejerKernel T (x - u) ≤
          ∫ u : ℝ, fejerKernel T (x - u) :=
        MeasureTheory.setIntegral_le_integral hshift
          (Filter.Eventually.of_forall fun u ↦ fejerKernel_nonneg hT _)
      have heq_one : ∫ u : ℝ, fejerKernel T (x - u) = 1 := by
        have h1 : ∫ u : ℝ, fejerKernel T (x - u) = ∫ u : ℝ, fejerKernel T (u - x) := by
          congr 1; ext u; rw [← fejerKernel_even T (u - x)]; congr 1; ring
        rw [h1, MeasureTheory.integral_sub_right_eq_self (fejerKernel T) x,
          integral_fejerKernel_eq_one hT]
      exact hle_all.trans_eq heq_one
    nlinarith
  linarith

/- Part 4D: Local factorization of `L₄` and `ℓ` on `ball (1/2) (T + 1)` -/

lemma analyticOrderAt_L₄_ne_top (z : ℂ) : analyticOrderAt L₄ z ≠ ⊤ := by
  intro htop
  have h0 := (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) (analyticOrderAt_eq_top.mp htop)
  exact L₄_real_ne_zero zero_lt_one (by simpa using h0 (Set.mem_univ (1 : ℂ)))

lemma hasDerivAt_conj_comp_conj {g : ℂ → ℂ} {w g' : ℂ} (hg : HasDerivAt g g' (conj w)) :
    HasDerivAt (fun z : ℂ ↦ conj (g (conj z))) (conj g') w := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have hconj_nhds : Filter.Tendsto (fun h : ℂ ↦ conj h) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Filter.Tendsto (fun h : ℂ ↦ conj h) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa using (Complex.continuous_conj.tendsto (0 : ℂ))
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
  have hcomp := (Complex.continuous_conj.tendsto g').comp (hg.comp hconj_nhds)
  refine hcomp.congr fun h ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    Complex.conj_conj]

lemma analyticAt_conj_comp_conj {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) :
    AnalyticAt ℂ (fun w : ℂ ↦ conj (g (conj w))) (conj z₀) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ conj (g (conj w))) (Metric.ball (conj z₀) r) := by
    intro w hw
    have hcw : conj w ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have heq : conj w - z₀ = conj (w - conj z₀) := by simp [map_sub]
      rw [heq, Complex.norm_conj]
      exact hw
    have hd : DifferentiableAt ℂ g (conj w) := (hball hcw).differentiableAt
    exact (hasDerivAt_conj_comp_conj hd.hasDerivAt).differentiableAt.differentiableWithinAt
  exact (hdiff.analyticOnNhd Metric.isOpen_ball) (conj z₀) (Metric.mem_ball_self hr)

lemma analyticOrderAt_L₄_conj (z : ℂ) : analyticOrderAt L₄ (conj z) = analyticOrderAt L₄ z := by
  have hne : analyticOrderAt L₄ z ≠ ⊤ := analyticOrderAt_L₄_ne_top z
  set m : ℕ := (analyticOrderAt L₄ z).toNat
  have hm : analyticOrderAt L₄ z = (m : ℕ∞) := (ENat.natCast_toNat hne).symm
  have hL_an : AnalyticAt ℂ L₄ z :=
    (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
  obtain ⟨g, hg_an, hgz, hfeq⟩ := (hL_an.analyticOrderAt_eq_natCast.mp hm)
  have hL_an_c : AnalyticAt ℂ L₄ (conj z) :=
    (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ) (conj z) (Set.mem_univ _)
  rw [hm, hL_an_c.analyticOrderAt_eq_natCast]
  refine ⟨fun w ↦ conj (g (conj w)), analyticAt_conj_comp_conj hg_an, ?_, ?_⟩
  · simpa [Complex.conj_conj] using hgz
  · have hcont : Filter.Tendsto (fun w : ℂ ↦ conj w) (𝓝 (conj z)) (𝓝 z) := by
      simpa [Complex.conj_conj] using Complex.continuous_conj.tendsto (conj z)
    filter_upwards [hcont.eventually hfeq] with w hw
    have hLw : L₄ w = conj (L₄ (conj w)) := by
      rw [L₄_conj, Complex.conj_conj]
    rw [hLw, hw]
    simp [smul_eq_mul, map_mul, map_pow, map_sub]

lemma extract_L₄_zeros
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → Complex.exp (ℓ s) = L₄ s)
    {T : ℝ} (hT : 2 ≤ T) :
    ∃ (S_all : Finset ℂ) (ℓ_H : ℂ → ℂ) (c₀ : ℂ),
      (∀ ρ ∈ S_all, ρ ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1) ∧ ρ.re ≤ 1 / 2 ∧ L₄ ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1), L₄ ρ = 0 → ρ ∈ S_all) ∧
      DifferentiableOn ℂ ℓ_H (Metric.ball (1 / 2 : ℂ) (T + 1)) ∧
      (∀ s ∈ Metric.ball (1 / 2 : ℂ) (T + 1), 1 / 2 < s.re →
        ℓ s = c₀ + ℓ_H s +
          ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) * Complex.log (s - ρ)) ∧
      (∀ s ∈ Metric.ball (1 / 2 : ℂ) (T + 1), 1 / 2 < s.re →
        deriv L₄ s / L₄ s = deriv ℓ_H s +
          ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) := by
  classical
  let U : Set ℂ := Metric.closedBall (1 / 2 : ℂ) (T + 1)
  let B : Set ℂ := Metric.ball (1 / 2 : ℂ) (T + 1)
  have hL_an : AnalyticOnNhd ℂ L₄ U :=
    (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hL_mer : MeromorphicOn L₄ U := hL_an.meromorphicOn
  let D := MeromorphicOn.divisor L₄ U
  have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall (1 / 2 : ℂ) (T + 1))
  let S_all : Finset ℂ := hD_fin.toFinset
  have hD_eq_nat : ∀ ρ ∈ U, D ρ = ((analyticOrderAt L₄ ρ).toNat : ℤ) := by
    intro ρ hρ
    have h1 := MeromorphicOn.AnalyticOnNhd.divisor_apply hL_an hρ
    have hne : analyticOrderAt L₄ ρ ≠ ⊤ := analyticOrderAt_L₄_ne_top ρ
    have hm : analyticOrderAt L₄ ρ = ((analyticOrderAt L₄ ρ).toNat : ℕ∞) := (ENat.natCast_toNat hne).symm
    change D ρ = _
    dsimp [D]
    rw [h1, hm]
    simp
  have hS_mem : ∀ ρ ∈ S_all, ρ ∈ U ∧ ρ.re ≤ 1 / 2 ∧ L₄ ρ = 0 := by
    intro ρ hρ
    have hsupp : D ρ ≠ 0 := by simpa [S_all] using hρ
    have hρU : ρ ∈ U := by
      by_contra hnot
      exact hsupp (D.apply_eq_zero_of_notMem hnot)
    have hpos : (0 : ℕ) < (analyticOrderAt L₄ ρ).toNat := by
      rw [hD_eq_nat ρ hρU] at hsupp
      omega
    have hord_ne : analyticOrderAt L₄ ρ ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have hL0 : L₄ ρ = 0 := by
      by_contra hne0
      exact hord_ne ((hL_an ρ hρU).analyticOrderAt_eq_zero.mpr hne0)
    have hre : ρ.re ≤ 1 / 2 := by
      by_contra hgt
      push Not at hgt
      exact hzf ρ hgt hL0
    exact ⟨hρU, hre, hL0⟩
  have hS_complete : ∀ ρ ∈ U, L₄ ρ = 0 → ρ ∈ S_all := by
    intro ρ hρU hL0
    have hne : analyticOrderAt L₄ ρ ≠ ⊤ := analyticOrderAt_L₄_ne_top ρ
    have hord_ne : analyticOrderAt L₄ ρ ≠ 0 := by
      intro h0
      exact ((hL_an ρ hρU).analyticOrderAt_eq_zero.mp h0) hL0
    have hpos : (0 : ℕ) < (analyticOrderAt L₄ ρ).toNat := by
      have hm : ((analyticOrderAt L₄ ρ).toNat : ℕ∞) = analyticOrderAt L₄ ρ := ENat.natCast_toNat hne
      by_contra h0
      have h0' : (analyticOrderAt L₄ ρ).toNat = 0 := by omega
      rw [h0', Nat.cast_zero] at hm
      exact hord_ne hm.symm
    have hsupp : D ρ ≠ 0 := by
      rw [hD_eq_nat ρ hρU]
      exact_mod_cast hpos.ne'
    simpa [S_all] using hsupp
  -- Extract zeros via MeromorphicOn.extract_zeros_poles
  have hmer_ne_top : ∀ u : U, meromorphicOrderAt L₄ u ≠ ⊤ := fun u ↦ by
    rw [(hL_an u.1 u.2).meromorphicOrderAt_eq]
    intro htop
    have hne := analyticOrderAt_L₄_ne_top u.1
    rw [← ENat.natCast_toNat hne] at htop
    simp at htop
  obtain ⟨H, hH_an, hH_ne, hL_codisc⟩ :=
    MeromorphicOn.extract_zeros_poles hL_mer hmer_ne_top hD_fin
  -- Upgrade codiscrete equality to every point of open ball B
  let P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S_all, (z - ρ) ^ (analyticOrderAt L₄ ρ).toNat
  have hfinprod_eq : ∀ z : ℂ, (∏ᶠ u : ℂ, (fun w : ℂ ↦ w - u) ^ D u) z = P z := by
    intro z
    have hfin_fn : (Function.mulSupport fun u : ℂ ↦ (fun w : ℂ ↦ w - u) ^ D u) ⊆ (S_all : Set ℂ) := by
      intro u hu
      simp only [Function.mem_mulSupport] at hu
      have hDu : D u ≠ 0 := by
        intro h0; apply hu; ext w; simp [h0]
      simpa [S_all] using hDu
    have hsub : (Function.mulSupport fun u : ℂ ↦ (z - u) ^ D u) ⊆ (S_all : Set ℂ) := by
      intro u hu
      simp only [Function.mem_mulSupport] at hu
      have hDu : D u ≠ 0 := by intro h0; rw [h0, zpow_zero] at hu; exact hu rfl
      simpa [S_all] using hDu
    rw [finprod_apply (S_all.finite_toSet.subset hfin_fn)]
    change (∏ᶠ i : ℂ, (z - i) ^ D i) = P z
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    refine Finset.prod_congr rfl fun ρ hρ ↦ ?_
    rw [hD_eq_nat ρ (hS_mem ρ hρ).1, zpow_natCast]
  have hL_eq_B : ∀ z ∈ B, L₄ z = P z * H z := by
    intro z hzB
    have hzU : z ∈ U := Metric.ball_subset_closedBall hzB
    have hS_cod : {w : ℂ | L₄ w = P w * H w} ∈ Filter.codiscreteWithin U := by
      filter_upwards [hL_codisc] with w hw
      have hw' : L₄ w = (∏ᶠ u : ℂ, (fun x : ℂ ↦ x - u) ^ D u) w * H w := by
        simpa [D, Pi.smul_apply', smul_eq_mul] using hw
      rwa [hfinprod_eq w] at hw'
    have hmem_nhdsNE : {w : ℂ | L₄ w = P w * H w} ∈ 𝓝[≠] z := by
      have h1 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hS_cod z hzU
      have hU_nhds : U ∈ 𝓝[≠] z :=
        nhdsWithin_le_nhds (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hzB)
          Metric.ball_subset_closedBall)
      filter_upwards [h1, hU_nhds] with w hw1 hwU
      rcases hw1 with h | h
      · exact h
      · exact absurd hwU h
    have hc1 : ContinuousAt L₄ z := differentiable_L₄.continuous.continuousAt
    have hc2 : ContinuousAt (fun w ↦ P w * H w) z := by
      have hPc : Continuous P := by dsimp [P]; fun_prop
      exact hPc.continuousAt.mul (hH_an z hzU).continuousAt
    have hneBot : (𝓝[≠] z).NeBot := inferInstance
    exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.Eventually.mono hmem_nhdsNE fun w hw ↦ hw.symm))
  -- Holomorphic logarithm ℓ_H of H on open convex ball B
  have hH_diff_B : DifferentiableOn ℂ H B :=
    (hH_an.mono Metric.ball_subset_closedBall).differentiableOn
  have hH_ne_B : ∀ z ∈ B, H z ≠ 0 := fun z hz ↦ hH_ne ⟨z, Metric.ball_subset_closedBall hz⟩
  obtain ⟨ℓ_H, hℓH_diff, hℓH_exp⟩ := exists_holomorphic_log_on_convex Metric.isOpen_ball
    (convex_ball (1 / 2 : ℂ) (T + 1)) ⟨1 / 2, Metric.mem_ball_self (by linarith)⟩
    hH_diff_B hH_ne_B
  -- Compare ℓ and ℓ_H + ∑ m(ρ) log(s - ρ) on open convex W = B ∩ {1/2 < re}
  let W : Set ℂ := B ∩ {s : ℂ | 1 / 2 < s.re}
  have hWo : IsOpen W := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hWc : Convex ℝ W := (convex_ball _ _).inter (convex_halfSpace_re_gt (1 / 2 : ℝ))
  let z₀ : ℂ := 3 / 4
  have hz₀W : z₀ ∈ W := by
    refine ⟨?_, by simp [z₀]; norm_num⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have : z₀ - (1 / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by dsimp [z₀]; norm_num
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  let logSum : ℂ → ℂ := fun s ↦
    ℓ_H s + ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) * Complex.log (s - ρ)
  have hlogSum_diff : DifferentiableOn ℂ logSum W := by
    refine (hℓH_diff.mono Set.inter_subset_left).add ?_
    refine DifferentiableOn.fun_sum fun ρ hρ ↦ ?_
    refine DifferentiableOn.const_mul ?_ _
    intro s hsW
    have hsre : (1 : ℝ) / 2 < s.re := hsW.2
    have hslit : s - ρ ∈ Complex.slitPlane := by
      left
      simp only [Complex.sub_re]
      linarith [(hS_mem ρ hρ).2.1]
    exact (DifferentiableAt.clog ((differentiableAt_id).sub (differentiableAt_const ρ)) hslit).differentiableWithinAt
  have hlogSum_exp : ∀ s ∈ W, Complex.exp (logSum s) = L₄ s := by
    intro s hsW
    have hsre : (1 : ℝ) / 2 < s.re := hsW.2
    dsimp [logSum]
    rw [Complex.exp_add, hℓH_exp s hsW.1, Complex.exp_sum, hL_eq_B s hsW.1, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun ρ hρ ↦ ?_
    have hne : s - ρ ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.zero_re] at hre
      linarith [(hS_mem ρ hρ).2.1]
    rw [Complex.exp_nat_mul, Complex.exp_log hne]
  let c₀ : ℂ := ℓ z₀ - logSum z₀
  have hc₀_exp : Complex.exp c₀ = 1 := by
    dsimp [c₀]
    rw [Complex.exp_sub, hℓ_exp z₀ hz₀W.2, hlogSum_exp z₀ hz₀W, div_self (hzf z₀ hz₀W.2)]
  have hEqW : Set.EqOn ℓ (fun s ↦ c₀ + logSum s) W := by
    refine eqOn_of_exp_eqOn_convex hWo hWc (hℓ_diff.mono Set.inter_subset_right)
      ((differentiableOn_const c₀).add hlogSum_diff) (fun s hsW ↦ ?_) hz₀W (by dsimp [c₀]; ring)
    rw [hℓ_exp s hsW.2, Complex.exp_add, hc₀_exp, one_mul, hlogSum_exp s hsW]
  refine ⟨S_all, ℓ_H, c₀, hS_mem, hS_complete, hℓH_diff, ?_, ?_⟩
  · intro s hsB hsre
    have h := hEqW ⟨hsB, hsre⟩
    dsimp [logSum] at h
    rw [h]; ring
  · intro s hsB hsre
    have hsW : s ∈ W := ⟨hsB, hsre⟩
    have hW_nhds : W ∈ 𝓝 s := hWo.mem_nhds hsW
    have hd1 : HasDerivAt ℓ (deriv L₄ s / L₄ s) s := by
      rw [← deriv_ℓ_eq hzf ℓ hℓ_diff hℓ_exp hsre]
      exact (hℓ_diff.differentiableAt (Filter.mem_of_superset hW_nhds Set.inter_subset_right)).hasDerivAt
    have hd2 : HasDerivAt (fun z ↦ c₀ + logSum z)
        (deriv ℓ_H s + ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) s := by
      have hd_H : HasDerivAt ℓ_H (deriv ℓ_H s) s :=
        (hℓH_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hsB)).hasDerivAt
      have hd_sum : HasDerivAt
          (fun z ↦ ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) * Complex.log (z - ρ))
          (∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) s := by
        have hterm : ∀ ρ ∈ S_all,
            HasDerivAt (fun z : ℂ ↦ ((analyticOrderAt L₄ ρ).toNat : ℂ) * Complex.log (z - ρ))
              (((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) s := by
          intro ρ hρ
          have hslit : s - ρ ∈ Complex.slitPlane := by
            left; simp only [Complex.sub_re]; linarith [hsre, (hS_mem ρ hρ).2.1]
          have hsub : HasDerivAt (fun z : ℂ ↦ z - ρ) 1 s := by
            simpa using (hasDerivAt_id s).fun_sub (hasDerivAt_const s ρ)
          have hlog : HasDerivAt (fun z : ℂ ↦ Complex.log (z - ρ)) (1 / (s - ρ)) s := by
            simpa using hsub.clog hslit
          have hmul := hlog.const_mul ((analyticOrderAt L₄ ρ).toNat : ℂ)
          have heq : ((analyticOrderAt L₄ ρ).toNat : ℂ) * (1 / (s - ρ)) =
              ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ) := mul_one_div _ _
          rwa [heq] at hmul
        exact HasDerivAt.fun_sum hterm
      have htot := (hasDerivAt_const s c₀).fun_add (hd_H.fun_add hd_sum)
      simpa using htot
    have heq_nhds : ℓ =ᶠ[𝓝 s] fun z ↦ c₀ + logSum z := by
      filter_upwards [hW_nhds] with z hz
      exact hEqW hz
    exact (hd1.congr_of_eventuallyEq heq_nhds.symm).unique hd2

/- Part 4E: Limits as ε → 0⁺ and x → ∞, and Pillar 3 -/

end GoldbachChebyshevModFour
