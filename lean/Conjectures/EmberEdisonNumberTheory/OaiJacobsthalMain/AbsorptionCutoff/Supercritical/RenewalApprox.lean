import Conjectures.EmberEdisonNumberTheory.OaiJacobsthalMain.AbsorptionCutoff.Supercritical.RenewalSinc

/-
SPDX-License-Identifier: Apache-2.0
Adapted from BennyAvelin/AbsorptionCutoff at 41c45c6d72e979419e46224bb7b4be5cee31f2b5.
https://github.com/BennyAvelin/AbsorptionCutoff
Source AbsorptionCutoff.Supercritical.RenewalApprox
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin

-/

open MeasureTheory
open scoped Convolution ENNReal NNReal FourierTransform

namespace AbsorptionCutoff

namespace Renewal

noncomputable def smoothKernel (a t : ℝ) : ℝ := (a / 2) * sincSq (a * t)

lemma smoothKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : 0 ≤ smoothKernel a t :=
  mul_nonneg (by linarith) (sincSq_nonneg _)

lemma continuous_smoothKernel (a : ℝ) : Continuous (smoothKernel a) :=
  continuous_const.mul (continuous_sincSq.comp (continuous_const.mul continuous_id))

lemma integrable_smoothKernel {a : ℝ} (ha : 0 < a) : Integrable (smoothKernel a) :=
  (integrable_sincSq.comp_mul_left' (ne_of_gt ha)).const_mul (a / 2)

theorem integral_smoothKernel {a : ℝ} (ha : 0 < a) : ∫ t : ℝ, smoothKernel a t = 1 := by
  have hdil : (∫ t : ℝ, sincSq (a * t)) = |a⁻¹| • ∫ x : ℝ, sincSq x :=
    Measure.integral_comp_mul_left sincSq a
  simp only [smoothKernel]
  rw [integral_const_mul, hdil, integral_sincSq, abs_of_pos (inv_pos.2 ha), smul_eq_mul]
  field_simp

lemma smoothKernel_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    smoothKernel a t ≤ 4 * a * (1 + (a * t) ^ 2)⁻¹ := by
  have h := sincSq_le (a * t)
  have ha2 : 0 < a / 2 := by linarith
  calc smoothKernel a t = (a / 2) * sincSq (a * t) := rfl
    _ ≤ (a / 2) * (8 * (1 + (a * t) ^ 2)⁻¹) := by
        exact mul_le_mul_of_nonneg_left h (le_of_lt ha2)
    _ = 4 * a * (1 + (a * t) ^ 2)⁻¹ := by ring

lemma ofReal_smoothKernel_eq (a : ℝ) :
    (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ))
      = fun t : ℝ => ((a / 2 : ℝ) : ℂ) * (fun u : ℝ => ((sincSq u : ℝ) : ℂ)) (a * t) := by
  funext t
  simp only [smoothKernel]
  push_cast
  ring

theorem fourier_ofReal_smoothKernel {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ)) ξ
      = (1 / 2 : ℂ) * 𝓕 (fun x : ℝ => ((sincSq x : ℝ) : ℂ)) (ξ / a) := by
  have hdil := fourier_comp_mul_left (fun u : ℝ => ((sincSq u : ℝ) : ℂ)) ha ξ
  rw [ofReal_smoothKernel_eq a, fourier_const_mul, hdil, Complex.real_smul, ← mul_assoc]
  congr 1
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  push_cast
  field_simp

theorem fourier_ofReal_smoothKernel_eq_zero {a : ℝ} (ha : 0 < a) {ξ : ℝ} (hξ : 2 * a < |ξ|) :
    𝓕 (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ)) ξ = 0 := by
  rw [ofReal_smoothKernel_eq a, fourier_const_mul,
    fourier_comp_mul_left_eq_zero ha (fun _ ht => fourier_ofReal_sincSq_eq_zero ht)
      (by rwa [mul_comm a 2]), mul_zero]

theorem fourier_ofReal_smoothKernel_zero {a : ℝ} (ha : 0 < a) :
    𝓕 (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ)) 0 = 1 := by
  have hofReal : (∫ x : ℝ, ((smoothKernel a x : ℝ) : ℂ))
      = ((∫ x : ℝ, smoothKernel a x : ℝ) : ℂ) := integral_ofReal
  rw [fourier_zero_eq_integral, hofReal, integral_smoothKernel ha]
  norm_num

theorem norm_fourier_ofReal_smoothKernel_sub_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖𝓕 (fun x : ℝ => ((smoothKernel a x : ℝ) : ℂ)) t
      - 𝓕 (fun x : ℝ => ((smoothKernel a x : ℝ) : ℂ)) 0‖ ≤ 1 / (2 * a) * |t| := by
  rw [fourier_ofReal_smoothKernel ha, fourier_ofReal_smoothKernel ha, zero_div, ← mul_sub,
    norm_mul]
  have h := norm_fourier_ofReal_sincSq_sub_le (t / a)
  rw [one_mul, abs_div, abs_of_pos ha] at h
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hnorm]
  calc 1 / 2 * ‖𝓕 (fun x : ℝ => ((sincSq x : ℝ) : ℂ)) (t / a)
        - 𝓕 (fun x : ℝ => ((sincSq x : ℝ) : ℂ)) 0‖
      ≤ 1 / 2 * (|t| / a) := by linarith
    _ = 1 / (2 * a) * |t| := by field_simp

lemma integrable_ofReal_smoothKernel {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ)) :=
  (integrable_smoothKernel ha).ofReal

noncomputable def smoothed (w : ℝ → ℂ) (a : ℝ) : ℝ → ℂ :=
  w ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ))

theorem fourier_smoothed_eq_zero {w : ℝ → ℂ} (hw : Integrable w) {a : ℝ} (ha : 0 < a)
    {ξ : ℝ} (hξ : 2 * a < |ξ|) : 𝓕 (smoothed w a) ξ = 0 := by
  rw [smoothed, Real.fourier_mul_convolution_eq hw (integrable_ofReal_smoothKernel ha) ξ,
    fourier_ofReal_smoothKernel_eq_zero ha hξ, mul_zero]

theorem setIntegral_smoothKernel_compl_le {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : 0 < a) :
    ∫ u in {u : ℝ | δ < |u|}, smoothKernel a u ≤ 4 * (1 + δ ^ 2) * Real.pi / (a * δ ^ 2) := by
  set C : ℝ := 4 * (1 + δ ^ 2) / (a * δ ^ 2) with hC
  have hCpos : 0 < C := by positivity
  have hpt : ∀ u ∈ {u : ℝ | δ < |u|}, smoothKernel a u ≤ C * (1 + u ^ 2)⁻¹ := by
    intro u hu
    replace hu : δ < |u| := hu
    refine (smoothKernel_le ha u).trans ?_
    have hu2 : δ ^ 2 < u ^ 2 := by
      rw [← sq_abs u]; exact pow_lt_pow_left₀ hu hδ.le two_ne_zero
    have h1 : (0 : ℝ) < 1 + (a * u) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 + u ^ 2 := by positivity
    have h3 : (0 : ℝ) < a * δ ^ 2 := by positivity
    rw [hC, div_mul_eq_mul_div, ← sub_nonneg]
    have expand : 4 * (1 + δ ^ 2) * (1 + u ^ 2)⁻¹ / (a * δ ^ 2) - 4 * a * (1 + (a * u) ^ 2)⁻¹
        = 4 * ((1 + δ ^ 2) * (1 + (a * u) ^ 2) - a ^ 2 * δ ^ 2 * (1 + u ^ 2))
            / (a * δ ^ 2 * (1 + u ^ 2) * (1 + (a * u) ^ 2)) := by
      field_simp
    rw [expand]
    have key : a ^ 2 * δ ^ 2 * (1 + u ^ 2) ≤ (1 + δ ^ 2) * (1 + (a * u) ^ 2) := by nlinarith
    exact div_nonneg (by linarith) (by positivity)
  have hmeas : MeasurableSet {u : ℝ | δ < |u|} :=
    measurableSet_lt measurable_const measurable_norm
  calc ∫ u in {u : ℝ | δ < |u|}, smoothKernel a u
      ≤ ∫ u in {u : ℝ | δ < |u|}, C * (1 + u ^ 2)⁻¹ :=
        setIntegral_mono_on (integrable_smoothKernel ha).integrableOn
          (integrable_inv_one_add_sq.const_mul C).integrableOn hmeas hpt
    _ ≤ ∫ u : ℝ, C * (1 + u ^ 2)⁻¹ :=
        setIntegral_le_integral (integrable_inv_one_add_sq.const_mul C)
          (Filter.Eventually.of_forall fun u => by positivity)
    _ = 4 * (1 + δ ^ 2) * Real.pi / (a * δ ^ 2) := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq, hC]
        ring

lemma smoothed_apply (w : ℝ → ℂ) (a x : ℝ) :
    smoothed w a x = ∫ u : ℝ, w u * ((smoothKernel a (x - u) : ℝ) : ℂ) := by
  rw [smoothed, convolution_def]
  rfl

lemma smoothed_apply' (w : ℝ → ℂ) (a x : ℝ) :
    smoothed w a x = ∫ u : ℝ, w (x - u) * ((smoothKernel a u : ℝ) : ℂ) :=
  convolution_mul_swap

theorem exists_forall_norm_smoothed_sub_le {w : ℝ → ℂ} (hwc : Continuous w)
    (hws : HasCompactSupport w) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ a, A ≤ a → ∀ x : ℝ, ‖smoothed w a x - w x‖ ≤ ε := by
  obtain ⟨M, hM⟩ := hws.exists_bound_of_continuous hwc
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  obtain ⟨δ₀, hδ₀, hδw⟩ := Metric.uniformContinuous_iff.1
    (hws.uniformContinuous_of_continuous hwc) (ε / 2) (by linarith)

  set δ : ℝ := δ₀ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨max 1 (16 * M * (1 + δ ^ 2) * Real.pi / (ε * δ ^ 2)), lt_of_lt_of_le one_pos
    (le_max_left _ _), fun a hA x => ?_⟩
  have ha : 0 < a := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hA)
  have hmeas : MeasurableSet {u : ℝ | δ < |u|} :=
    measurableSet_lt measurable_const measurable_norm

  have hKint := integrable_smoothKernel ha
  have hbdd : ∀ u : ℝ, ‖w (x - u) * ((smoothKernel a u : ℝ) : ℂ)‖ ≤ M * smoothKernel a u := by
    intro u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (smoothKernel_nonneg ha.le _)]
    exact mul_le_mul_of_nonneg_right (hM _) (smoothKernel_nonneg ha.le _)
  have hint1 : Integrable fun u : ℝ => w (x - u) * ((smoothKernel a u : ℝ) : ℂ) := by
    refine Integrable.mono' (hKint.const_mul M)
      (((hwc.comp (continuous_const.sub continuous_id)).mul
        (Complex.continuous_ofReal.comp (continuous_smoothKernel a))).aestronglyMeasurable)
      (Filter.Eventually.of_forall hbdd)
  have hofReal : (∫ u : ℝ, ((smoothKernel a u : ℝ) : ℂ))
      = ((∫ u : ℝ, smoothKernel a u : ℝ) : ℂ) := integral_ofReal
  have hconst : (∫ u : ℝ, w x * ((smoothKernel a u : ℝ) : ℂ)) = w x := by
    rw [integral_const_mul, hofReal, integral_smoothKernel ha]
    simp
  have hsplit : (∫ u : ℝ, (w (x - u) - w x) * ((smoothKernel a u : ℝ) : ℂ))
      = smoothed w a x - w x := by
    have hlin : (∫ u : ℝ, (w (x - u) - w x) * ((smoothKernel a u : ℝ) : ℂ))
        = (∫ u : ℝ, w (x - u) * ((smoothKernel a u : ℝ) : ℂ))
          - ∫ u : ℝ, w x * ((smoothKernel a u : ℝ) : ℂ) := by
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
        (integral_sub hint1 ((hKint.ofReal).const_mul (w x)))
      dsimp only
      ring
    rw [hlin, hconst, smoothed_apply']

  set g : ℝ → ℝ := fun u => ε / 2 * smoothKernel a u
    + 2 * M * Set.indicator {u : ℝ | δ < |u|} (smoothKernel a) u with hg
  have hgint : Integrable g :=
    (hKint.const_mul _).add ((hKint.indicator hmeas).const_mul _)
  have hdom : ∀ u : ℝ, ‖(w (x - u) - w x) * ((smoothKernel a u : ℝ) : ℂ)‖ ≤ g u := by
    intro u
    have hK0 : 0 ≤ smoothKernel a u := smoothKernel_nonneg ha.le _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK0]
    by_cases hu : δ < |u|
    · have h2M : ‖w (x - u) - w x‖ ≤ 2 * M :=
        le_trans (norm_sub_le _ _) (by linarith [hM (x - u), hM x])
      have : Set.indicator {u : ℝ | δ < |u|} (smoothKernel a) u = smoothKernel a u := by
        rw [Set.indicator_apply, if_pos (show u ∈ {u : ℝ | δ < |u|} from hu)]
      rw [hg]
      simp only [this]
      nlinarith [mul_nonneg hε.le hK0]
    · have hdist : dist (x - u) x < δ₀ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
        have := not_lt.1 hu
        rw [hδdef] at this
        linarith
      have hsmall : ‖w (x - u) - w x‖ ≤ ε / 2 := by
        have := hδw hdist
        rw [dist_eq_norm] at this
        linarith
      have : Set.indicator {u : ℝ | δ < |u|} (smoothKernel a) u = 0 := by
        rw [Set.indicator_apply, if_neg (show u ∉ {u : ℝ | δ < |u|} from hu)]
      rw [hg]
      simp only [this]
      nlinarith
  rw [← hsplit]
  refine le_trans (norm_integral_le_of_norm_le hgint (Filter.Eventually.of_forall hdom)) ?_

  rw [hg, integral_add ((hKint.const_mul _)) ((hKint.indicator hmeas).const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator hmeas, integral_smoothKernel ha,
    mul_one]
  have htail : ∫ u in {u : ℝ | δ < |u|}, smoothKernel a u
      ≤ 4 * (1 + δ ^ 2) * Real.pi / (a * δ ^ 2) := setIntegral_smoothKernel_compl_le hδ ha
  have hnum : 16 * M * (1 + δ ^ 2) * Real.pi / (ε * δ ^ 2) ≤ a := (le_max_right _ _).trans hA
  have hpos : (0 : ℝ) < ε * δ ^ 2 := by positivity
  rw [div_le_iff₀ hpos] at hnum
  have hfin : 2 * M * (4 * (1 + δ ^ 2) * Real.pi / (a * δ ^ 2)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < a * δ ^ 2)]
    nlinarith [Real.pi_pos]
  have hmono : 2 * M * (∫ u in {u : ℝ | δ < |u|}, smoothKernel a u)
      ≤ 2 * M * (4 * (1 + δ ^ 2) * Real.pi / (a * δ ^ 2)) :=
    mul_le_mul_of_nonneg_left htail (by linarith)
  linarith

theorem norm_smoothed_le_of_support {w : ℝ → ℂ} (hw : Integrable w) {R : ℝ}
    (hsupp : ∀ u : ℝ, R < |u| → w u = 0) {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : R < |x|) :
    ‖smoothed w a x‖ ≤ (∫ u : ℝ, ‖w u‖) * (4 / (a * (|x| - R) ^ 2)) := by
  have hd : 0 < |x| - R := by linarith
  have hbound : ∀ u : ℝ, ‖w u * ((smoothKernel a (x - u) : ℝ) : ℂ)‖
      ≤ ‖w u‖ * (4 / (a * (|x| - R) ^ 2)) := by
    intro u
    by_cases hu : R < |u|
    · simp [hsupp u hu]
    · replace hu : |u| ≤ R := not_lt.1 hu
      have hxu : |x| - R ≤ |x - u| := by
        have := abs_sub_abs_le_abs_sub x u
        linarith
      have hxu0 : 0 < |x - u| := lt_of_lt_of_le hd hxu
      have hsq : a ^ 2 * (|x| - R) ^ 2 ≤ 1 + (a * (x - u)) ^ 2 := by
        have h1 : (|x| - R) ^ 2 ≤ (x - u) ^ 2 := by
          rw [← sq_abs (x - u)]
          exact pow_le_pow_left₀ hd.le hxu 2
        nlinarith [sq_nonneg a]
      have hker : smoothKernel a (x - u) ≤ 4 / (a * (|x| - R) ^ 2) := by
        refine (smoothKernel_le ha (x - u)).trans ?_
        have hpos : (0 : ℝ) < a ^ 2 * (|x| - R) ^ 2 := by positivity
        have hinv : (1 + (a * (x - u)) ^ 2)⁻¹ ≤ (a ^ 2 * (|x| - R) ^ 2)⁻¹ := inv_anti₀ hpos hsq
        calc 4 * a * (1 + (a * (x - u)) ^ 2)⁻¹ ≤ 4 * a * (a ^ 2 * (|x| - R) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 4 / (a * (|x| - R) ^ 2) := by field_simp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (smoothKernel_nonneg ha.le _)]
      exact mul_le_mul_of_nonneg_left hker (norm_nonneg _)
  rw [smoothed_apply]
  refine le_trans (norm_integral_le_of_norm_le (hw.norm.mul_const _)
    (Filter.Eventually.of_forall hbound)) ?_
  rw [integral_mul_const]

lemma exists_radius_of_hasCompactSupport {w : ℝ → ℂ} (hws : HasCompactSupport w) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, R < |x| → w x = 0 := by
  obtain ⟨r, hr⟩ := hws.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max r 0, le_max_right _ _, fun x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have h := hr hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
  have hx' : max r 0 < |x| := hx
  linarith [le_max_left r (0 : ℝ)]

theorem exists_driNorm_smoothed_sub_lt {w : ℝ → ℂ} (hwc : Continuous w)
    (hws : HasCompactSupport w) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ driNorm (fun x => ‖w x - smoothed w a x‖ₑ) < ENNReal.ofReal ε := by
  obtain ⟨R, hR0, hR⟩ := exists_radius_of_hasCompactSupport hws
  have hwi : Integrable w := hwc.integrable_of_hasCompactSupport hws
  set L : ℝ := ∫ u : ℝ, ‖w u‖ with hLdef
  have hL0 : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  set C : ℝ := 4 * L * (1 + (1 + R) ^ 2) with hCdef
  have hC0 : 0 ≤ C := by positivity

  set p : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (1 + x ^ 2)⁻¹ with hpdef
  set D : ℝ := (driNorm p).toReal with hDdef
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDeq : driNorm p = ENNReal.ofReal D :=
    (ENNReal.ofReal_toReal driNorm_ofReal_inv_one_add_sq_ne_top).symm

  set S : Finset ℤ := Finset.Icc (-((⌈R⌉₊ + 2 : ℕ) : ℤ)) ((⌈R⌉₊ + 2 : ℕ) : ℤ) with hSdef
  set M : ℕ := S.card with hMdef
  set ε₁ : ℝ := ε / (3 * (M + 1)) with hε₁def
  have hMcast : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hden : (0 : ℝ) < 3 * ((M : ℝ) + 1) := by linarith
  have hε₁0 : 0 < ε₁ := by rw [hε₁def]; exact div_pos hε hden
  obtain ⟨A, hA0, hA⟩ := exists_forall_norm_smoothed_sub_le hwc hws hε₁0
  set a : ℝ := max A (max 1 (3 * C * D / ε)) with hadef
  have ha : 0 < a := lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_right A _))
  have haA : A ≤ a := le_max_left _ _
  have haC : 3 * C * D / ε ≤ a := (le_max_right _ _).trans (le_max_right A _)
  refine ⟨a, ha, ?_⟩

  have hcell : ∀ k : ℤ, cellSup (fun x => ‖w x - smoothed w a x‖ₑ) k
      ≤ Set.indicator (↑S : Set ℤ) (fun _ => ENNReal.ofReal ε₁) k
        + Set.indicator ((↑S : Set ℤ)ᶜ)
            (fun k => ENNReal.ofReal (C / a) * cellSup p k) k := by
    intro k
    by_cases hk : k ∈ S
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hk),
        Set.indicator_of_notMem
          (fun hc => (Set.mem_compl_iff _ _).1 hc (Finset.mem_coe.2 hk)), add_zero]
      refine iSup₂_le fun x _ => ?_
      change ‖w x - smoothed w a x‖ₑ ≤ ENNReal.ofReal ε₁
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by rw [norm_sub_rev]; exact hA a haA x)
    · rw [Set.indicator_of_notMem (fun h => hk (Finset.mem_coe.1 h)),
        Set.indicator_of_mem (Set.mem_compl fun h => hk (Finset.mem_coe.1 h)), zero_add]
      refine iSup₂_le fun x hx => ?_

      rw [Set.mem_Icc] at hx
      have hkint : ((⌈R⌉₊ + 2 : ℕ) : ℤ) + 1 ≤ |k| := by
        rw [hSdef, Finset.mem_Icc] at hk
        rcases le_or_gt 0 k with hk0 | hk0
        · rw [abs_of_nonneg hk0]; omega
        · rw [abs_of_neg hk0]; omega
      have hkR : (⌈R⌉₊ : ℝ) + 3 ≤ |(k : ℝ)| := by
        have hcast : ((((⌈R⌉₊ + 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by
          exact_mod_cast hkint
        rw [Int.cast_abs] at hcast
        push_cast at hcast
        linarith
      have hRle : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
      have hxabs : R + 1 ≤ |x| := by
        rcases le_or_gt 0 ((k : ℝ)) with hk0 | hk0
        · rw [abs_of_nonneg hk0] at hkR
          rw [abs_of_nonneg (by linarith [hx.1])]
          linarith [hx.1]
        · rw [abs_of_neg hk0] at hkR
          rw [abs_of_nonpos (by linarith [hx.2])]
          linarith [hx.2]
      have hxR : R < |x| := by linarith
      have hw0 : w x = 0 := hR x hxR
      have hfar := norm_smoothed_le_of_support hwi hR ha hxR

      have ht1 : (1 : ℝ) ≤ |x| - R := by linarith
      have ht2 : (1 : ℝ) ≤ (|x| - R) ^ 2 := by nlinarith [ht1]
      have ht3 : |x| - R ≤ (|x| - R) ^ 2 := by nlinarith [ht1]
      have hkey : 1 + x ^ 2 ≤ (1 + (1 + R) ^ 2) * (|x| - R) ^ 2 := by
        rw [← sq_abs x]
        nlinarith [mul_le_mul_of_nonneg_left ht3 (by linarith : (0 : ℝ) ≤ 2 * R),
          mul_le_mul_of_nonneg_left ht2 (sq_nonneg R), ht2]
      have hdom : L * (4 / (a * (|x| - R) ^ 2)) ≤ C / a * (1 + x ^ 2)⁻¹ := by
        have hp1 : (0 : ℝ) < a * (|x| - R) ^ 2 := by positivity
        have hp2 : (0 : ℝ) < a * (1 + x ^ 2) := by positivity
        rw [show L * (4 / (a * (|x| - R) ^ 2)) = (4 * L) / (a * (|x| - R) ^ 2) by ring,
          show C / a * (1 + x ^ 2)⁻¹ = C / (a * (1 + x ^ 2)) by field_simp,
          div_le_div_iff₀ hp1 hp2, hCdef]
        nlinarith [mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 4 * L * a)]
      calc ‖w x - smoothed w a x‖ₑ = ENNReal.ofReal ‖smoothed w a x‖ := by
            rw [hw0, zero_sub, enorm_neg, ofReal_norm]
        _ ≤ ENNReal.ofReal (C / a * (1 + x ^ 2)⁻¹) :=
            ENNReal.ofReal_le_ofReal (le_trans hfar hdom)
        _ = ENNReal.ofReal (C / a) * p x := by
            rw [hpdef, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (C / a) * cellSup p k := by
            gcongr
            exact le_cellSup ⟨hx.1, hx.2⟩

  have hnear : (∑' k : ℤ, Set.indicator (↑S : Set ℤ) (fun _ => ENNReal.ofReal ε₁) k)
      = (M : ℝ≥0∞) * ENNReal.ofReal ε₁ := by
    rw [tsum_eq_sum (s := S)
      fun k hk => Set.indicator_of_notMem (fun h => hk (Finset.mem_coe.1 h)) _]
    rw [Finset.sum_congr rfl fun k hk => Set.indicator_of_mem (Finset.mem_coe.2 hk) _,
      Finset.sum_const, nsmul_eq_mul]
  have hfarsum : (∑' k : ℤ, Set.indicator ((↑S : Set ℤ)ᶜ)
        (fun k => ENNReal.ofReal (C / a) * cellSup p k) k)
      ≤ ENNReal.ofReal (C / a) * driNorm p := by
    rw [driNorm_def, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun k => Set.indicator_le_self _ _ k
  calc driNorm (fun x => ‖w x - smoothed w a x‖ₑ)
      ≤ ∑' k : ℤ, (Set.indicator (↑S : Set ℤ) (fun _ => ENNReal.ofReal ε₁) k
          + Set.indicator ((↑S : Set ℤ)ᶜ)
              (fun k => ENNReal.ofReal (C / a) * cellSup p k) k) :=
        ENNReal.tsum_le_tsum hcell
    _ = (∑' k : ℤ, Set.indicator (↑S : Set ℤ) (fun _ => ENNReal.ofReal ε₁) k)
          + ∑' k : ℤ, Set.indicator ((↑S : Set ℤ)ᶜ)
              (fun k => ENNReal.ofReal (C / a) * cellSup p k) k := ENNReal.tsum_add
    _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal ε₁ + ENNReal.ofReal (C / a) * ENNReal.ofReal D := by
        rw [hnear, ← hDeq]; exact add_le_add le_rfl hfarsum
    _ = ENNReal.ofReal ((M : ℝ) * ε₁ + C / a * D) := by
        rw [ENNReal.ofReal_add (mul_nonneg hMcast hε₁0.le)
            (mul_nonneg (div_nonneg hC0 ha.le) hD0),
          ENNReal.ofReal_mul (Nat.cast_nonneg M),
          ENNReal.ofReal_mul (div_nonneg hC0 ha.le), ENNReal.ofReal_natCast]
    _ < ENNReal.ofReal ε := by
        refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
        have h1 : (M : ℝ) * ε₁ < ε / 3 := by
          rw [hε₁def, mul_div_assoc', div_lt_div_iff₀ hden (by norm_num : (0:ℝ) < 3)]
          nlinarith [Nat.cast_nonneg (α := ℝ) M, hε]
        have h2 : C / a * D ≤ ε / 3 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ ha (by norm_num : (0:ℝ) < 3)]
          rw [div_le_iff₀ hε] at haC
          nlinarith [hC0, hD0, ha.le]
        linarith

lemma integrable_smoothed {w : ℝ → ℂ} (hw : Integrable w) {a : ℝ} (ha : 0 < a) :
    Integrable (smoothed w a) :=
  hw.integrable_convolution _ (integrable_ofReal_smoothKernel ha)

lemma continuous_smoothed {w : ℝ → ℂ} (hwc : Continuous w) (hws : HasCompactSupport w)
    {a : ℝ} (ha : 0 < a) : Continuous (smoothed w a) :=
  hws.continuous_convolution_left _ hwc (integrable_ofReal_smoothKernel ha).locallyIntegrable

lemma continuous_fourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner)
    hf

lemma integrable_fourier_smoothed {w : ℝ → ℂ} (hw : Integrable w) {a : ℝ} (ha : 0 < a) :
    Integrable (𝓕 (smoothed w a)) := by
  have hcont : Continuous (𝓕 (smoothed w a)) :=
    continuous_fourier_of_integrable (integrable_smoothed hw ha)
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * a)) (b := 2 * a)) fun ξ hξ => ?_
  refine fourier_smoothed_eq_zero hw ha ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hξ
  rcases abs_cases ξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hξ with h | h <;> linarith

theorem norm_fourier_sub_fourier_zero_le {w : ℝ → ℂ} (hw : Integrable w)
    (hxw : Integrable (fun x : ℝ => (x : ℂ) * w x)) (t : ℝ) :
    ‖𝓕 w t - 𝓕 w 0‖ ≤ (2 * Real.pi * ∫ x : ℝ, ‖(x : ℂ) * w x‖) * |t| := by
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ => Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) • w v)
      volume := by
    simp only [smul_eq_mul]
    exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul hw.1
  have hint1 : Integrable
      (fun v : ℝ => Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) • w v) := by
    refine Integrable.mono' hw.norm hmeas (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hb : ∀ v : ℝ,
      ‖Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) • w v - w v‖
        ≤ 2 * Real.pi * |t| * ‖(v : ℂ) * w v‖ := by
    intro v
    have hz : Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) • w v - w v
        = (Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) - 1) * w v := by
      rw [smul_eq_mul]; ring
    have hexp : ‖Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ 2 * Real.pi * |v| * |t| := by
      have h1 : ‖Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) - 1‖
          ≤ |(-2 * Real.pi * (inner ℝ v t) : ℝ)| := by
        rw [mul_comm]
        simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := (-2 * Real.pi * (inner ℝ v t) : ℝ))
      refine h1.trans (le_of_eq ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
      norm_num
      ring
    rw [hz, norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) - 1‖ * ‖w v‖
        ≤ (2 * Real.pi * |v| * |t|) * ‖w v‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ = 2 * Real.pi * |t| * (|v| * ‖w v‖) := by ring
  rw [Real.fourier_eq', fourier_zero_eq_integral, ← integral_sub hint1 hw]
  refine le_trans (norm_integral_le_of_norm_le (hxw.norm.const_mul _)
    (Filter.Eventually.of_forall hb)) ?_
  rw [integral_const_mul]
  exact le_of_eq (by ring)

lemma norm_fourier_le_integral_norm {w : ℝ → ℂ} (hw : Integrable w) (t : ℝ) :
    ‖𝓕 w t‖ ≤ ∫ x : ℝ, ‖w x‖ := by
  rw [Real.fourier_eq']
  refine norm_integral_le_of_norm_le hw.norm (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem norm_fourier_smoothed_sub_le {w : ℝ → ℂ} (hw : Integrable w)
    (hxw : Integrable (fun x : ℝ => (x : ℂ) * w x)) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖𝓕 (smoothed w a) t - 𝓕 (smoothed w a) 0‖
      ≤ ((∫ x : ℝ, ‖w x‖) * (1 / (2 * a)) + 2 * Real.pi * ∫ x : ℝ, ‖(x : ℂ) * w x‖) * |t| := by
  have hfac : ∀ ξ : ℝ, 𝓕 (smoothed w a) ξ
      = 𝓕 w ξ * 𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) ξ := fun ξ => by
    rw [smoothed, Real.fourier_mul_convolution_eq hw (integrable_ofReal_smoothKernel ha) ξ]
  have hG0norm : ‖𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) 0‖ = 1 := by
    rw [fourier_ofReal_smoothKernel_zero ha, norm_one]
  have hsplit : 𝓕 (smoothed w a) t - 𝓕 (smoothed w a) 0
      = 𝓕 w t * (𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) t
            - 𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) 0)
        + (𝓕 w t - 𝓕 w 0) * 𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) 0 := by
    rw [hfac t, hfac 0]; ring
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul, hG0norm, mul_one]
  have h1 : ‖𝓕 w t‖ * ‖𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) t
        - 𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) 0‖
      ≤ (∫ x : ℝ, ‖w x‖) * (1 / (2 * a) * |t|) :=
    mul_le_mul (norm_fourier_le_integral_norm hw t)
      (norm_fourier_ofReal_smoothKernel_sub_le ha t) (norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)
  have h2 := norm_fourier_sub_fourier_zero_le hw hxw t
  calc ‖𝓕 w t‖ * ‖𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) t
          - 𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) 0‖ + ‖𝓕 w t - 𝓕 w 0‖
      ≤ (∫ x : ℝ, ‖w x‖) * (1 / (2 * a) * |t|)
          + (2 * Real.pi * ∫ x : ℝ, ‖(x : ℂ) * w x‖) * |t| := add_le_add h1 h2
    _ = ((∫ x : ℝ, ‖w x‖) * (1 / (2 * a))
          + 2 * Real.pi * ∫ x : ℝ, ‖(x : ℂ) * w x‖) * |t| := by ring

theorem tendsto_tsum_integral_comp_sub_smoothed {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {C : ℝ≥0∞} (hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ C) (hCfin : C ≠ ∞)
    {w : ℝ → ℂ} (hwc : Continuous w) (hws : HasCompactSupport w) {a : ℝ} (ha : 0 < a)
    (hdri : driNorm (fun x => ‖smoothed w a x‖ₑ) ≠ ∞) :
    Filter.Tendsto (fun y : ℝ => ∑' n, ∫ s, smoothed w a (y - s) ∂(convPow μ n))
      Filter.atTop (nhds ((∫ x : ℝ, smoothed w a x) / ((∫ x, x ∂μ : ℝ) : ℂ))) := by
  have hwi : Integrable w := hwc.integrable_of_hasCompactSupport hws
  have hxws : HasCompactSupport (fun x : ℝ => (x : ℂ) * w x) := hws.mul_left
  have hxw : Integrable (fun x : ℝ => (x : ℂ) * w x) :=
    (Complex.continuous_ofReal.mul hwc).integrable_of_hasCompactSupport hxws
  have h1 : (0 : ℝ) ≤ ∫ x : ℝ, ‖w x‖ := integral_nonneg fun _ => norm_nonneg _
  have h2 : (0 : ℝ) ≤ ∫ x : ℝ, ‖(x : ℂ) * w x‖ := integral_nonneg fun _ => norm_nonneg _
  refine tendsto_of_tendsto_sum_integral_comp_sub_sincSq hμ hint hm
    (continuous_smoothed hwc hws ha) (integrable_smoothed hwi ha)
    (integrable_fourier_smoothed hwi ha)
    (fun t ht => fourier_smoothed_eq_zero hwi ha ht)
    (norm_fourier_smoothed_sub_le hwi hxw ha) ?_ ?_
  · have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    exact add_nonneg (mul_nonneg h1 (by positivity)) (mul_nonneg hpi h2)
  · exact fun y => (summable_integral_comp_sub_of_driNorm hC hCfin hdri y).hasSum.tendsto_sum_nat

theorem tendsto_tsum_integral_comp_sub_of_driNorm {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {θ : ℝ} (hθ : 0 < θ) (hlt : expTransform θ μ < 1)
    {z : ℝ → ℂ} (hzc : Continuous z) (hz : driNorm (fun x => ‖z x‖ₑ) ≠ ∞) :
    Filter.Tendsto (fun y : ℝ => ∑' n, ∫ s, z (y - s) ∂(convPow μ n))
      Filter.atTop (nhds ((∫ x : ℝ, z x) / ((∫ x, x ∂μ : ℝ) : ℂ))) := by

  obtain ⟨C₀, hC₀⟩ := exists_bound_renewalMeasure_Icc_of_expTransform hμ hint hm hθ hlt 1
  set K : ℝ := max C₀ 0 with hKdef
  have hK0 : 0 ≤ K := le_max_right _ _
  have hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ ENNReal.ofReal K := fun y =>
    (hC₀ y).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hCfin : ENNReal.ofReal K ≠ ∞ := ENNReal.ofReal_ne_top
  have hzi : Integrable z := integrable_of_driNorm hzc hz
  rw [Metric.tendsto_atTop]
  intro ε hε

  set δ : ℝ := ε / (2 * (K + (∫ x, x ∂μ)⁻¹ + 1)) with hδdef
  have hmpos : 0 < (∫ x, x ∂μ)⁻¹ := inv_pos.2 hm
  have hden : 0 < 2 * (K + (∫ x, x ∂μ)⁻¹ + 1) := by linarith
  have hδ : 0 < δ := div_pos hε hden

  obtain ⟨w, hwc, hws, -, hzw⟩ :=
    exists_hasCompactSupport_driNorm_sub_lt hzc hz
      (ENNReal.ofReal_pos.2 (half_pos hδ))
  obtain ⟨a, ha, hwv⟩ := exists_driNorm_smoothed_sub_lt hwc hws (half_pos hδ)
  set v : ℝ → ℂ := smoothed w a with hvdef
  have hvc : Continuous v := continuous_smoothed hwc hws ha

  have hzv : driNorm (fun x => ‖z x - v x‖ₑ) < ENNReal.ofReal δ := by
    refine lt_of_le_of_lt (driNorm_enorm_sub_le_add z w v) ?_
    calc driNorm (fun x => ‖z x - w x‖ₑ) + driNorm (fun x => ‖w x - v x‖ₑ)
        < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
          ENNReal.add_lt_add hzw hwv
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          norm_num
  have hzvfin : driNorm (fun x => ‖z x - v x‖ₑ) ≠ ∞ := hzv.ne_top
  have hvfin : driNorm (fun x => ‖v x‖ₑ) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hz, hzvfin⟩) (driNorm_enorm_le_add_sub z v)
  have hvi : Integrable v := integrable_of_driNorm hvc hvfin

  have hser : ∀ y : ℝ, ‖(∑' n, ∫ s, z (y - s) ∂(convPow μ n))
      - ∑' n, ∫ s, v (y - s) ∂(convPow μ n)‖
        ≤ (ENNReal.ofReal K * driNorm (fun x => ‖z x - v x‖ₑ)).toReal := fun y =>
    norm_tsum_integral_comp_sub_sub_le hC hCfin hzc hvc hz hvfin hzvfin y
  have hbound1 : (ENNReal.ofReal K * driNorm (fun x => ‖z x - v x‖ₑ)).toReal ≤ K * δ := by
    have hle : ENNReal.ofReal K * driNorm (fun x => ‖z x - v x‖ₑ)
        ≤ ENNReal.ofReal (K * δ) := by
      rw [ENNReal.ofReal_mul hK0]
      gcongr
    calc (ENNReal.ofReal K * driNorm (fun x => ‖z x - v x‖ₑ)).toReal
        ≤ (ENNReal.ofReal (K * δ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = K * δ := ENNReal.toReal_ofReal (by positivity)

  have hint2 : ‖(∫ x : ℝ, z x) - ∫ x : ℝ, v x‖ ≤ δ := by
    refine (norm_integral_sub_le_driNorm hzi hvi hzvfin).trans ?_
    calc (driNorm (fun x => ‖z x - v x‖ₑ)).toReal
        ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hzv.le
      _ = δ := ENNReal.toReal_ofReal hδ.le
  have hmne : (∫ x, x ∂μ) ≠ 0 := ne_of_gt hm
  have htarget : ‖(∫ x : ℝ, v x) / ((∫ x, x ∂μ : ℝ) : ℂ)
      - (∫ x : ℝ, z x) / ((∫ x, x ∂μ : ℝ) : ℂ)‖ ≤ (∫ x, x ∂μ)⁻¹ * δ := by
    rw [div_sub_div_same, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
      div_le_iff₀ hm, norm_sub_rev]
    calc ‖(∫ x : ℝ, z x) - ∫ x : ℝ, v x‖ ≤ δ := hint2
      _ = (∫ x, x ∂μ)⁻¹ * δ * (∫ x, x ∂μ) := by field_simp

  have hlim := tendsto_tsum_integral_comp_sub_smoothed hμ hint hm hC hCfin hwc hws ha hvfin
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨Y, hY⟩ := hlim (ε / 2) (half_pos hε)
  refine ⟨Y, fun y hy => ?_⟩
  have hnear := hY y hy
  rw [dist_eq_norm] at hnear ⊢
  set A : ℂ := ∑' n, ∫ s, z (y - s) ∂(convPow μ n) with hAdef
  set B : ℂ := ∑' n, ∫ s, v (y - s) ∂(convPow μ n) with hBdef
  set P : ℂ := (∫ x : ℝ, v x) / ((∫ x, x ∂μ : ℝ) : ℂ) with hPdef
  set Q : ℂ := (∫ x : ℝ, z x) / ((∫ x, x ∂μ : ℝ) : ℂ) with hQdef
  have hδeq : δ * (2 * (K + (∫ x, x ∂μ)⁻¹ + 1)) = ε := by rw [hδdef]; field_simp
  calc ‖A - Q‖ = ‖(A - B) + ((B - P) + (P - Q))‖ := by congr 1; ring
    _ ≤ ‖A - B‖ + ‖(B - P) + (P - Q)‖ := norm_add_le _ _
    _ ≤ ‖A - B‖ + (‖B - P‖ + ‖P - Q‖) := by gcongr; exact norm_add_le _ _
    _ ≤ K * δ + (ε / 2 + (∫ x, x ∂μ)⁻¹ * δ) :=
        (add_le_add) ((hser y).trans hbound1) (add_le_add hnear.le htarget)
    _ < ε := by nlinarith [hδ, hK0, hmpos.le]

theorem tendsto_tsum_integral_comp_sub_of_driNorm_real {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {θ : ℝ} (hθ : 0 < θ) (hlt : expTransform θ μ < 1)
    {z : ℝ → ℝ} (hzc : Continuous z) (hz : driNorm (fun x => ‖z x‖ₑ) ≠ ∞) :
    Filter.Tendsto (fun y : ℝ => ∑' n, ∫ s, z (y - s) ∂(convPow μ n))
      Filter.atTop (nhds ((∫ x : ℝ, z x) / (∫ x, x ∂μ))) := by
  have hz' : driNorm (fun x => ‖((z x : ℝ) : ℂ)‖ₑ) ≠ ∞ := by
    simpa [enorm_eq_nnnorm] using hz
  have h := tendsto_tsum_integral_comp_sub_of_driNorm hμ hint hm hθ hlt
    (z := fun x => ((z x : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hzc) hz'
  have hlim : ((∫ x : ℝ, ((z x : ℝ) : ℂ)) / ((∫ x, x ∂μ : ℝ) : ℂ))
      = (((∫ x : ℝ, z x) / (∫ x, x ∂μ) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, ← Complex.ofReal_div]
  rw [hlim] at h
  rw [← Filter.tendsto_ofReal_iff]
  refine h.congr fun y => ?_
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n => integral_complex_ofReal

end Renewal

end AbsorptionCutoff
