import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.DiagonalContourCore
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.DiagonalContourStirling
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsComplexAnalysisRectangleIntegrals
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsComplexAnalysisVerticalLineShift

namespace HeathBrown1979

open Complex Real MeasureTheory Set Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

noncomputable section
/-! ### 5. Higher-order pole vertical shift for `exp(2 L w + w^2) / w^m` -/

private lemma rectangleBoundary_pow_neg_eq_zero {k : ℕ} (hk : 2 ≤ k) {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T) :
    rectangleBoundary (fun u : ℂ => u ^ (-(k : ℤ))) (⟨-c, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) = 0 := by
  let p : ℤ := -(k : ℤ) + 1
  have hp : p ≠ 0 := by dsimp [p]; omega
  let P : ℂ → ℂ := fun u => u ^ p / (p : ℂ)
  have hP_deriv : ∀ u : ℂ, u ≠ 0 → HasDerivAt P (u ^ (-(k : ℤ))) u := by
    intro u hu
    have h := (hasDerivAt_zpow p u (Or.inl hu)).div_const (p : ℂ)
    refine h.congr_deriv ?_
    have hpC : (p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hp
    have hexp : p - 1 = -(k : ℤ) := by dsimp [p]; omega
    rw [hexp, mul_div_cancel_left₀ _ hpC]
  have hhoriz : ∀ y : ℝ, y ≠ 0 →
      ∫ x in (-c)..c, (((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))) =
        P ((c : ℂ) + (y : ℂ) * Complex.I) - P ((-c : ℂ) + (y : ℂ) * Complex.I) := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun x h => by
      have := congrArg Complex.im h; simp at this; exact hy this
    have hd : ∀ x ∈ Set.uIcc (-c) c,
        HasDerivAt (fun r : ℝ => P ((r : ℂ) + (y : ℂ) * Complex.I))
          (((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))) x := by
      intro x _
      have h1C : HasDerivAt (fun w : ℂ => w + (y : ℂ) * Complex.I) 1 (x : ℂ) :=
        (hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * Complex.I)
      have hC0 := HasDerivAt.comp (x : ℂ) (hP_deriv _ (hne x)) h1C
      have hC : HasDerivAt (fun w : ℂ => P (w + (y : ℂ) * Complex.I))
          (((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))) (x : ℂ) :=
        hC0.congr_deriv (mul_one _)
      exact hC.comp_ofReal
    have hcont : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))) :=
      continuous_iff_continuousAt.mpr fun x => by
        have hg : Continuous (fun r : ℝ => (r : ℂ) + (y : ℂ) * Complex.I) :=
          Complex.continuous_ofReal.add continuous_const
        exact ContinuousAt.zpow₀ hg.continuousAt (-(k : ℤ)) (Or.inl (hne x))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.continuousOn.intervalIntegrable
    simpa only [Complex.ofReal_neg] using h
  have hvert : ∀ x : ℝ, x ≠ 0 →
      Complex.I * ∫ y in (-T)..T, (((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))) =
        P ((x : ℂ) + (T : ℂ) * Complex.I) - P ((x : ℂ) + (-T : ℂ) * Complex.I) := by
    intro x hx
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h => by
      have := congrArg Complex.re h; simp at this; exact hx this
    have hd : ∀ y ∈ Set.uIcc (-T) T,
        HasDerivAt (fun r : ℝ => P ((x : ℂ) + (r : ℂ) * Complex.I))
          (Complex.I * (((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)))) y := by
      intro y _
      have h1C : HasDerivAt (fun w : ℂ => (x : ℂ) + w * Complex.I) Complex.I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (x : ℂ)
      have hC0 := HasDerivAt.comp (y : ℂ) (hP_deriv _ (hne y)) h1C
      have hC : HasDerivAt (fun w : ℂ => P ((x : ℂ) + w * Complex.I))
          (Complex.I * (((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)))) (y : ℂ) :=
        hC0.congr_deriv (mul_comm _ _)
      exact hC.comp_ofReal
    have hcont : Continuous (fun y : ℝ => Complex.I * (((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)))) :=
      continuous_const.mul (continuous_iff_continuousAt.mpr fun y => by
        have hg : Continuous (fun r : ℝ => (x : ℂ) + (r : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact ContinuousAt.zpow₀ hg.continuousAt (-(k : ℤ)) (Or.inl (hne y)))
    rw [← intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.continuousOn.intervalIntegrable
    simpa only [Complex.ofReal_neg] using h
  unfold rectangleBoundary
  dsimp only
  rw [hhoriz (-T) (neg_ne_zero.mpr hT.ne'), hhoriz T hT.ne',
    hvert c hc.ne', hvert (-c) (neg_ne_zero.mpr hc.ne')]
  simp only [Complex.ofReal_neg]
  ring

private lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    have hint_s : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      intervalIntegrable_finset_sum_aux s f a b fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [h1, intervalIntegral.integral_add (hf i (Finset.mem_insert_self _ _)) hint_s,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private lemma vertical_pole_shift {F : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (a : Fin m → ℂ) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hF_eq : ∀ w : ℂ, F w = (∑ j : Fin m, a j * w ^ (j : ℕ)) + w ^ m * G w)
    {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (hbound : ∀ x ∈ Icc (-c) c, ∀ v : ℝ, ‖F ((x : ℂ) + (v : ℂ) * Complex.I)‖ ≤ D / (1 + v ^ 2)) :
    (∫ v : ℝ, F ((c : ℂ) + (v : ℂ) * Complex.I) / ((c : ℂ) + (v : ℂ) * Complex.I) ^ m) -
      (∫ v : ℝ, F (-(c : ℂ) + (v : ℂ) * Complex.I) / (-(c : ℂ) + (v : ℂ) * Complex.I) ^ m) =
      2 * Real.pi * a ⟨m - 1, by omega⟩ := by
  let K : ℂ → ℂ := fun w => F w / w ^ m
  let L : ℝ → ℂ := fun v => K (-(c : ℂ) + (v : ℂ) * Complex.I)
  let R : ℝ → ℂ := fun v => K ((c : ℂ) + (v : ℂ) * Complex.I)
  let E : ℝ → ℂ := fun v => ∫ x in (-c)..c, K ((x : ℂ) + (v : ℂ) * Complex.I)
  have hcc : -c ≤ c := by linarith
  have hFcont : Continuous F := by
    have hEq : F = fun w => (∑ j : Fin m, a j * w ^ (j : ℕ)) + w ^ m * G w := funext hF_eq
    rw [hEq]
    have hGc : Continuous G := hG.continuous
    fun_prop
  have hi : ∀ u : ℝ, |u| = c → Integrable (fun v : ℝ => K ((u : ℂ) + (v : ℂ) * Complex.I)) := by
    intro u hu
    have hc' : ∀ v : ℝ, c ≤ ‖(u : ℂ) + (v : ℂ) * Complex.I‖ := fun v => by
      simpa [hu] using Complex.abs_re_le_norm ((u : ℂ) + (v : ℂ) * Complex.I)
    have hn : ∀ v : ℝ, ((u : ℂ) + (v : ℂ) * Complex.I) ^ m ≠ 0 := fun v =>
      pow_ne_zero m (norm_pos_iff.mp (hc.trans_le (hc' v)))
    have hcont : Continuous (fun v : ℝ => K ((u : ℂ) + (v : ℂ) * Complex.I)) :=
      (hFcont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).div
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow m) hn
    refine (integrable_inv_one_add_sq.const_mul (D / c ^ m)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with v
    dsimp only [K]; rw [norm_div, norm_pow]
    have hpow : c ^ m ≤ ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ^ m := pow_le_pow_left₀ hc.le (hc' v) m
    have hum : u ∈ Icc (-c) c := abs_le.mp (le_of_eq hu)
    calc ‖F ((u : ℂ) + (v : ℂ) * Complex.I)‖ / ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ^ m
        ≤ (D / (1 + v ^ 2)) / c ^ m := div_le_div₀ (by positivity) (hbound u hum v) (by positivity) hpow
      _ = D / c ^ m * (1 + v ^ 2)⁻¹ := by ring
  have il : Integrable L := by simpa only [Complex.ofReal_neg] using hi (-c) (by rw [abs_neg, abs_of_pos hc])
  have ir : Integrable R := hi c (abs_of_pos hc)
  have hE : ∀ {v : ℝ}, 1 ≤ |v| → ‖E v‖ ≤ (2 * c * D) / (1 + v ^ 2) := by
    intro v hv
    have hp : ∀ x ∈ Icc (-c) c, ‖K ((x : ℂ) + (v : ℂ) * Complex.I)‖ ≤ D / (1 + v ^ 2) := by
      intro x hx
      have h1 : 1 ≤ ‖(x : ℂ) + (v : ℂ) * Complex.I‖ :=
        hv.trans (by simpa using Complex.abs_im_le_norm ((x : ℂ) + (v : ℂ) * Complex.I))
      dsimp only [K]; rw [norm_div, norm_pow]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ h1)).trans (hbound x hx v)
    have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := -c) (b := c)
      (f := fun x : ℝ => K ((x : ℂ) + (v : ℂ) * Complex.I)) (C := D / (1 + v ^ 2))
      (fun x hx => hp x (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hcc] using hx)))
    change ‖E v‖ ≤ _ at he
    rw [abs_of_nonneg (sub_nonneg.mpr hcc)] at he
    exact he.trans_eq (by ring)
  have htail : Tendsto (fun v : ℝ => (2 * c * D) / (1 + v ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have hEu : Tendsto E atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv; exact hE (hv.trans (le_abs_self v))) htail)
  have hEl : Tendsto (fun v => E (-v)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
          simpa only [abs_neg, neg_sq] using hE (v := -v) (by rw [abs_neg]; exact hv.trans (le_abs_self v))) htail)
  have hL := intervalIntegral_tendsto_integral il tendsto_neg_atTop_atBot tendsto_id
  have hR := intervalIntegral_tendsto_integral ir tendsto_neg_atTop_atBot tendsto_id
  have H := ((hEl.sub hEu).add ((tendsto_const_nhds (x := Complex.I)).mul hR)).sub
    ((tendsto_const_nhds (x := Complex.I)).mul hL)
  change Tendsto (fun T : ℝ => E (-T) - E T + Complex.I * (∫ y in (-T)..T, R y) -
      Complex.I * (∫ y in (-T)..T, L y))
    atTop (𝓝 (0 - 0 + Complex.I * (∫ y, R y) - Complex.I * (∫ y, L y))) at H
  -- Evaluate `rectangleBoundary K (-c - T*I) (c + T*I) = 2 * π * I * a (m - 1)` for `T > 0`
  have H' : ∀ᶠ T : ℝ in atTop,
      E (-T) - E T + Complex.I * (∫ y in (-T)..T, R y) - Complex.I * (∫ y in (-T)..T, L y) =
        2 * Real.pi * Complex.I * a ⟨m - 1, by omega⟩ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hK_eq : ∀ w : ℂ, w ≠ 0 → K w = (∑ j : Fin m, a j * w ^ (-((m - (j : ℕ) : ℕ) : ℤ))) + G w := by
      intro w hw
      dsimp only [K]
      rw [hF_eq w, add_div, mul_div_cancel_left₀ _ (pow_ne_zero m hw), Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc, zpow_neg, zpow_natCast]
      have hpow : w ^ m = w ^ (j : ℕ) * w ^ (m - (j : ℕ)) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt j.isLt)]
      rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero (j : ℕ) hw), one_div]
    have hline_split : ∀ (P : ℝ → ℂ) (a0 b0 : ℝ), Continuous P → (∀ x : ℝ, P x ≠ 0) →
        ∫ x in a0..b0, K (P x) =
          (∑ j : Fin m, a j * ∫ x in a0..b0, (P x) ^ (-((m - (j : ℕ) : ℕ) : ℤ))) +
          ∫ x in a0..b0, G (P x) := by
      intro P a0 b0 hP hP0
      have hcongr : ∀ x ∈ Set.uIcc a0 b0, K (P x) =
          (∑ j : Fin m, a j * (P x) ^ (-((m - (j : ℕ) : ℕ) : ℤ))) + G (P x) :=
        fun x _ => hK_eq (P x) (hP0 x)
      rw [intervalIntegral.integral_congr hcongr]
      have hcont_j : ∀ j : Fin m, Continuous
          (fun x : ℝ => a j * (P x) ^ (-((m - (j : ℕ) : ℕ) : ℤ))) := fun j =>
        continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
          ContinuousAt.zpow₀ hP.continuousAt (-((m - (j : ℕ) : ℕ) : ℤ)) (Or.inl (hP0 x)))
      have hint_j : ∀ j : Fin m, IntervalIntegrable
          (fun x : ℝ => a j * (P x) ^ (-((m - (j : ℕ) : ℕ) : ℤ))) volume a0 b0 := fun j =>
        (hcont_j j).intervalIntegrable a0 b0
      have hint_sum : IntervalIntegrable
          (fun x : ℝ => ∑ j : Fin m, a j * (P x) ^ (-((m - (j : ℕ) : ℕ) : ℤ))) volume a0 b0 :=
        (continuous_finset_sum_aux Finset.univ _ fun j _ => hcont_j j).intervalIntegrable a0 b0
      have hint_G : IntervalIntegrable (fun x : ℝ => G (P x)) volume a0 b0 :=
        (hG.continuous.comp hP).intervalIntegrable a0 b0
      rw [intervalIntegral.integral_add hint_sum hint_G,
        intervalIntegral_finset_sum_aux Finset.univ _ a0 b0 fun j _ => hint_j j]
      simp_rw [intervalIntegral.integral_const_mul]
    have hrb : rectangleBoundary K (⟨-c, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) =
        (∑ j : Fin m, a j * rectangleBoundary (fun u => u ^ (-((m - (j : ℕ) : ℕ) : ℤ)))
          (⟨-c, -T⟩ : ℂ) (⟨c, T⟩ : ℂ)) + rectangleBoundary G (⟨-c, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) := by
      unfold rectangleBoundary
      simp only [Complex.ofReal_neg]
      have hc1 : Continuous (fun x : ℝ => (x : ℂ) + -(T : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      have hc2 : Continuous (fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      have hc3 : Continuous (fun y : ℝ => (c : ℂ) + (y : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hc4 : Continuous (fun y : ℝ => -(c : ℂ) + (y : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      rw [hline_split _ (-c) c hc1 (fun x h => by
            have := congrArg Complex.im h; simp at this; exact hT.ne' this),
        hline_split _ (-c) c hc2 (fun x h => by
            have := congrArg Complex.im h; simp at this; exact hT.ne' this),
        hline_split _ (-T) T hc3 (fun y h => by
            have := congrArg Complex.re h; simp at this; exact hc.ne' this),
        hline_split _ (-T) T hc4 (fun y h => by
            have := congrArg Complex.re h; simp at this; exact hc.ne' this)]
      let B : Fin m → ℂ := fun j => ∫ x in (-c)..c, ((x : ℂ) + -(T : ℂ) * Complex.I) ^ (-((m - (j : ℕ) : ℕ) : ℤ))
      let U : Fin m → ℂ := fun j => ∫ x in (-c)..c, ((x : ℂ) + (T : ℂ) * Complex.I) ^ (-((m - (j : ℕ) : ℕ) : ℤ))
      let Rp : Fin m → ℂ := fun j => ∫ y in (-T)..T, ((c : ℂ) + (y : ℂ) * Complex.I) ^ (-((m - (j : ℕ) : ℕ) : ℤ))
      let Lp : Fin m → ℂ := fun j => ∫ y in (-T)..T, (-(c : ℂ) + (y : ℂ) * Complex.I) ^ (-((m - (j : ℕ) : ℕ) : ℤ))
      have hsum : (∑ j : Fin m, a j * (B j - U j + Complex.I * Rp j - Complex.I * Lp j)) =
          (∑ j : Fin m, a j * B j) - (∑ j : Fin m, a j * U j) +
          Complex.I * (∑ j : Fin m, a j * Rp j) - Complex.I * (∑ j : Fin m, a j * Lp j) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      change ((∑ j : Fin m, a j * B j) + _) - ((∑ j : Fin m, a j * U j) + _) +
          Complex.I * ((∑ j : Fin m, a j * Rp j) + _) - Complex.I * ((∑ j : Fin m, a j * Lp j) + _) =
        (∑ j : Fin m, a j * (B j - U j + Complex.I * Rp j - Complex.I * Lp j)) + _
      rw [hsum]; ring
    have hrbG : rectangleBoundary G (⟨-c, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) = 0 :=
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn G _ _ hG.differentiableOn
    have hrb_sum : ∑ j : Fin m, a j * rectangleBoundary (fun u => u ^ (-((m - (j : ℕ) : ℕ) : ℤ)))
        (⟨-c, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) = 2 * Real.pi * Complex.I * a ⟨m - 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · have hm1 : m - (m - 1) = 1 := by omega
        simp only [hm1, Nat.cast_one, zpow_neg_one]
        have hker := rectangle_cauchyKernel_eq_one (p := 0) (z := ⟨-c, -T⟩) (w := ⟨c, T⟩)
          (by simpa using hc) (by simpa using hc) (by simpa using hT) (by simpa using hT)
        change 1 / (2 * (Real.pi : ℂ) * Complex.I) * rectangleBoundary (fun u => (u - 0)⁻¹)
          (⟨-c, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) = 1 at hker
        simp only [sub_zero] at hker
        have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have hval : rectangleBoundary (fun u : ℂ => u⁻¹) (⟨-c, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) =
            2 * Real.pi * Complex.I := by
          rw [one_div, ← div_eq_inv_mul] at hker
          simpa using (div_eq_iff hpiI).mp hker
        rw [hval]; ring
      · intro j _ hjne
        have hge2 : 2 ≤ m - (j : ℕ) := by
          have : (j : ℕ) ≠ m - 1 := fun h => hjne (Fin.ext h)
          have := j.isLt
          omega
        rw [rectangleBoundary_pow_neg_eq_zero hge2 hc hT, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hEq := hrb.trans (by rw [hrb_sum, hrbG, add_zero])
    simpa only [rectangleBoundary, Complex.ofReal_neg, E, R, L, K] using hEq
  have he := tendsto_nhds_unique H (tendsto_const_nhds.congr' (H'.mono fun _ hh => hh.symm))
  have hs : (∫ v, R v) - (∫ v, L v) = 2 * Real.pi * a ⟨m - 1, by omega⟩ := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination he
  simpa only [R, L, K] using hs

-- Exact degree-4 Taylor decomposition of `exp(2 * L * w) * exp(w^2)` for `m ∈ {1, 2, 3, 4, 5}`
private def expTaylorCoeff (L : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => 2 * (L : ℂ)
  | 2 => 2 * (L : ℂ) ^ 2 + 1
  | 3 => (4 / 3 : ℂ) * (L : ℂ) ^ 3 + 2 * (L : ℂ)
  | 4 => (2 / 3 : ℂ) * (L : ℂ) ^ 4 + 2 * (L : ℂ) ^ 2 + 1 / 2
  | _ => 0

private lemma norm_exp_sub_poly5_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)‖ ≤ 3 * ‖z‖ ^ 5 := by
  have h := Complex.exp_bound (x := z) (n := 5) hz (by norm_num)
  have hsum : (∑ m ∈ Finset.range 5, z ^ m / (m.factorial : ℂ)) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial, Nat.cast_one, div_one, Nat.cast_mul]
    ring
  rw [hsum] at h
  have hc : ((5 : ℕ).succ : ℝ) / ((5 : ℕ).factorial * (5 : ℕ)) ≤ 3 := by
    simp [Nat.factorial]; norm_num
  exact h.trans (mul_le_mul_of_nonneg_left hc (pow_nonneg (norm_nonneg z) 5) |>.trans_eq (mul_comm _ _))

private lemma exp_2Lw_sq_taylor (L : ℝ) (m : ℕ) (hm1 : 1 ≤ m) (hm5 : m ≤ 5) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ w : ℂ, Complex.exp (2 * (L : ℂ) * w) * Complex.exp (w ^ 2) =
        (∑ j : Fin m, expTaylorCoeff L j * w ^ (j : ℕ)) + w ^ m * G w := by
  let F : ℂ → ℂ := fun w => Complex.exp (2 * (L : ℂ) * w) * Complex.exp (w ^ 2)
  have hF : Differentiable ℂ F :=
    (Complex.differentiable_exp.comp ((differentiable_const _).fun_mul differentiable_id)).fun_mul
      (Complex.differentiable_exp.comp (differentiable_id.fun_pow 2))
  let g1 : ℂ → ℂ := dslope F 0
  let g2 : ℂ → ℂ := dslope g1 0
  let g3 : ℂ → ℂ := dslope g2 0
  let g4 : ℂ → ℂ := dslope g3 0
  let g5 : ℂ → ℂ := dslope g4 0
  have hd1 : Differentiable ℂ g1 := by
    rw [← differentiableOn_univ] at hF ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hF
  have hd2 : Differentiable ℂ g2 := by
    rw [← differentiableOn_univ] at hd1 ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hd1
  have hd3 : Differentiable ℂ g3 := by
    rw [← differentiableOn_univ] at hd2 ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hd2
  have hd4 : Differentiable ℂ g4 := by
    rw [← differentiableOn_univ] at hd3 ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hd3
  have hd5 : Differentiable ℂ g5 := by
    rw [← differentiableOn_univ] at hd4 ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hd4
  have e1 : ∀ w : ℂ, F w = F 0 + w * g1 w := fun w => by
    have := sub_smul_dslope F 0 w; simp only [sub_zero, smul_eq_mul] at this
    change F w = F 0 + w * dslope F 0 w; linear_combination -this
  have e2 : ∀ w : ℂ, g1 w = g1 0 + w * g2 w := fun w => by
    have := sub_smul_dslope g1 0 w; simp only [sub_zero, smul_eq_mul] at this
    change g1 w = g1 0 + w * dslope g1 0 w; linear_combination -this
  have e3 : ∀ w : ℂ, g2 w = g2 0 + w * g3 w := fun w => by
    have := sub_smul_dslope g2 0 w; simp only [sub_zero, smul_eq_mul] at this
    change g2 w = g2 0 + w * dslope g2 0 w; linear_combination -this
  have e4 : ∀ w : ℂ, g3 w = g3 0 + w * g4 w := fun w => by
    have := sub_smul_dslope g3 0 w; simp only [sub_zero, smul_eq_mul] at this
    change g3 w = g3 0 + w * dslope g3 0 w; linear_combination -this
  have e5 : ∀ w : ℂ, g4 w = g4 0 + w * g5 w := fun w => by
    have := sub_smul_dslope g4 0 w; simp only [sub_zero, smul_eq_mul] at this
    change g4 w = g4 0 + w * dslope g4 0 w; linear_combination -this
  have hdec : ∀ w : ℂ, F w = F 0 + g1 0 * w + g2 0 * w ^ 2 + g3 0 * w ^ 3 + g4 0 * w ^ 4 + w ^ 5 * g5 w := by
    intro w
    rw [e1 w, e2 w, e3 w, e4 w, e5 w]; ring
  -- Show `‖F w - ∑_{k<5} expTaylorCoeff L k * w^k‖ ≤ M * ‖w‖^5` for small `w`
  let r₀ : ℝ := (2 * |L| + 2)⁻¹
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hO5 : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, ‖w‖ ≤ r₀ →
      ‖F w - (expTaylorCoeff L 0 + expTaylorCoeff L 1 * w + expTaylorCoeff L 2 * w ^ 2 +
        expTaylorCoeff L 3 * w ^ 3 + expTaylorCoeff L 4 * w ^ 4)‖ ≤ M * ‖w‖ ^ 5 := by
    let B : ℝ := 2 * |L| + 2
    have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg L]
    refine ⟨3 * B ^ 5 + 32 * B ^ 8, by positivity, fun w hw => ?_⟩
    have hw1 : ‖w‖ ≤ 1 := hw.trans (by
      dsimp [r₀]; rw [inv_le_one₀ (by positivity)]; linarith [abs_nonneg L])
    have hz_norm : ‖2 * (L : ℂ) * w + w ^ 2‖ ≤ B * ‖w‖ := by
      calc ‖2 * (L : ℂ) * w + w ^ 2‖ ≤ ‖2 * (L : ℂ) * w‖ + ‖w ^ 2‖ := norm_add_le _ _
        _ = 2 * |L| * ‖w‖ + ‖w‖ ^ 2 := by
            simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        _ ≤ 2 * |L| * ‖w‖ + 1 * ‖w‖ := by nlinarith [norm_nonneg w]
        _ ≤ B * ‖w‖ := by dsimp [B]; nlinarith [norm_nonneg w]
    have hz1 : ‖2 * (L : ℂ) * w + w ^ 2‖ ≤ 1 := by
      calc ‖2 * (L : ℂ) * w + w ^ 2‖ ≤ B * ‖w‖ := hz_norm
        _ ≤ B * r₀ := mul_le_mul_of_nonneg_left hw (by positivity)
        _ = 1 := by dsimp [B, r₀]; field_simp [show (2 * |L| + 2 : ℝ) ≠ 0 by positivity]
    have hexp_eq : F w = Complex.exp (2 * (L : ℂ) * w + w ^ 2) := by
      dsimp only [F]; rw [Complex.exp_add]
    have hbd := norm_exp_sub_poly5_le hz1
    set z : ℂ := 2 * (L : ℂ) * w + w ^ 2
    have hpoly_diff : (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24) -
        (expTaylorCoeff L 0 + expTaylorCoeff L 1 * w + expTaylorCoeff L 2 * w ^ 2 +
          expTaylorCoeff L 3 * w ^ 3 + expTaylorCoeff L 4 * w ^ 4) =
        w ^ 5 * ((L : ℂ) + (4 / 3 : ℂ) * (L : ℂ) ^ 3 +
          ((1 / 6 : ℂ) + (L : ℂ) ^ 2) * w + (1 / 3 : ℂ) * (L : ℂ) * w ^ 2 + (1 / 24 : ℂ) * w ^ 3) := by
      simp only [z, expTaylorCoeff]; ring
    have hrem_bd : ‖(L : ℂ) + (4 / 3 : ℂ) * (L : ℂ) ^ 3 +
        ((1 / 6 : ℂ) + (L : ℂ) ^ 2) * w + (1 / 3 : ℂ) * (L : ℂ) * w ^ 2 + (1 / 24 : ℂ) * w ^ 3‖ ≤
        32 * B ^ 8 := by
      have hL_le : |L| ≤ B := by dsimp [B]; linarith [abs_nonneg L]
      have h1 : ‖(L : ℂ)‖ ≤ B := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hL_le
      have h2 : ‖(4 / 3 : ℂ) * (L : ℂ) ^ 3‖ ≤ 2 * B ^ 3 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have h43 : ‖(4 / 3 : ℂ)‖ = 4 / 3 := by norm_num
        rw [h43]
        have := pow_le_pow_left₀ (abs_nonneg L) hL_le 3
        nlinarith [pow_nonneg (show 0 ≤ B by positivity) 3]
      have h3 : ‖((1 / 6 : ℂ) + (L : ℂ) ^ 2) * w‖ ≤ 2 * B ^ 2 := by
        rw [norm_mul]
        have ha : ‖(1 / 6 : ℂ) + (L : ℂ) ^ 2‖ ≤ 2 * B ^ 2 := by
          calc ‖(1 / 6 : ℂ) + (L : ℂ) ^ 2‖ ≤ ‖(1 / 6 : ℂ)‖ + ‖(L : ℂ) ^ 2‖ := norm_add_le _ _
            _ ≤ 1 + B ^ 2 := by
                rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
                have h16 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
                rw [h16]; nlinarith [sq_abs L]
            _ ≤ 2 * B ^ 2 := by nlinarith
        exact (mul_le_mul ha hw1 (norm_nonneg w) (by positivity)).trans (by linarith)
      have h4 : ‖(1 / 3 : ℂ) * (L : ℂ) * w ^ 2‖ ≤ B := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
        rw [h13]
        have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        nlinarith [abs_nonneg L]
      have h5 : ‖(1 / 24 : ℂ) * w ^ 3‖ ≤ 1 := by
        rw [norm_mul, norm_pow]
        have h24 : ‖(1 / 24 : ℂ)‖ = 1 / 24 := by norm_num
        rw [h24]
        have hw3 : ‖w‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw1
        linarith
      have hB2 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by decide)
      have hB3 : B ^ 3 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by decide)
      have hB1' : B ≤ B ^ 8 := le_trans (by linarith) (pow_le_pow_right₀ hB1 (by decide : 1 ≤ 8))
      have h1B : 1 ≤ B ^ 8 := one_le_pow₀ hB1
      have t1 := norm_add_le ((L : ℂ) + (4 / 3 : ℂ) * (L : ℂ) ^ 3 +
          ((1 / 6 : ℂ) + (L : ℂ) ^ 2) * w + (1 / 3 : ℂ) * (L : ℂ) * w ^ 2) ((1 / 24 : ℂ) * w ^ 3)
      have t2 := norm_add_le ((L : ℂ) + (4 / 3 : ℂ) * (L : ℂ) ^ 3 +
          ((1 / 6 : ℂ) + (L : ℂ) ^ 2) * w) ((1 / 3 : ℂ) * (L : ℂ) * w ^ 2)
      have t3 := norm_add_le ((L : ℂ) + (4 / 3 : ℂ) * (L : ℂ) ^ 3)
          (((1 / 6 : ℂ) + (L : ℂ) ^ 2) * w)
      have t4 := norm_add_le (L : ℂ) ((4 / 3 : ℂ) * (L : ℂ) ^ 3)
      linarith
    have hsplit : F w - (expTaylorCoeff L 0 + expTaylorCoeff L 1 * w + expTaylorCoeff L 2 * w ^ 2 +
        expTaylorCoeff L 3 * w ^ 3 + expTaylorCoeff L 4 * w ^ 4) =
        (Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)) +
        ((1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24) -
          (expTaylorCoeff L 0 + expTaylorCoeff L 1 * w + expTaylorCoeff L 2 * w ^ 2 +
            expTaylorCoeff L 3 * w ^ 3 + expTaylorCoeff L 4 * w ^ 4)) := by
      rw [hexp_eq]; ring
    rw [hsplit, hpoly_diff]
    have htri := norm_add_le (Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
      (w ^ 5 * ((L : ℂ) + (4 / 3 : ℂ) * (L : ℂ) ^ 3 +
        ((1 / 6 : ℂ) + (L : ℂ) ^ 2) * w + (1 / 3 : ℂ) * (L : ℂ) * w ^ 2 + (1 / 24 : ℂ) * w ^ 3))
    rw [norm_mul, norm_pow] at htri
    have hz5 : ‖z‖ ^ 5 ≤ B ^ 5 * ‖w‖ ^ 5 := by
      calc ‖z‖ ^ 5 ≤ (B * ‖w‖) ^ 5 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 5
        _ = B ^ 5 * ‖w‖ ^ 5 := mul_pow B ‖w‖ 5
    have hm2 := mul_le_mul_of_nonneg_left hrem_bd (pow_nonneg (norm_nonneg w) 5)
    nlinarith
  -- Deduce `F 0 = c0, g1 0 = c1, g2 0 = c2, g3 0 = c3, g4 0 = c4`
  obtain ⟨M, hM, hMO⟩ := hO5
  obtain ⟨M5, hM5_nn, hM5⟩ : ∃ M5 : ℝ, 0 ≤ M5 ∧ ∀ w : ℂ, ‖w‖ ≤ r₀ → ‖g5 w‖ ≤ M5 := by
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r₀) := isCompact_closedBall 0 r₀
    obtain ⟨w₀, _, hmax⟩ := hcomp.exists_isMaxOn ⟨0, Metric.mem_closedBall_self hr₀.le⟩
      hd5.continuous.norm.continuousOn
    refine ⟨‖g5 w₀‖, norm_nonneg _, fun w hw => hmax (by simpa [Metric.mem_closedBall] using hw)⟩
  have hpoly_zero : ∀ (d0 d1 d2 d3 d4 : ℂ),
      (∀ w : ℂ, ‖w‖ ≤ r₀ → ‖d0 + d1 * w + d2 * w ^ 2 + d3 * w ^ 3 + d4 * w ^ 4‖ ≤ (M + M5) * ‖w‖ ^ 5) →
      d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 0 := by
    intro d0 d1 d2 d3 d4 hbd
    have hd0 : d0 = 0 := by
      have := hbd 0 (by simpa using hr₀.le)
      simpa using this
    subst hd0
    have hstep : ∀ (k : ℕ) (a : ℂ) (R : ℂ → ℂ),
        (∀ r : ℝ, 0 < r → r ≤ r₀ → ‖a * (r : ℂ) ^ k + (r : ℂ) ^ (k + 1) * R (r : ℂ)‖ ≤ (M + M5) * r ^ 5) →
        (∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ‖R (r : ℂ)‖ ≤ C_R) →
        k ≤ 4 → a = 0 := by
      intro k a R hR ⟨CR, hCR, hRbd⟩ hk
      by_contra ha
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      let r : ℝ := min r₀ (min 1 (‖a‖ / (2 * (CR + M + M5 + 1))))
      have hr_pos : 0 < r := by dsimp [r]; positivity
      have hr_r0 : r ≤ r₀ := min_le_left _ _
      have hr_1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hr_small : r ≤ ‖a‖ / (2 * (CR + M + M5 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 := hR r hr_pos hr_r0
      have htri : ‖a‖ * r ^ k - r ^ (k + 1) * CR ≤ ‖a * (r : ℂ) ^ k + (r : ℂ) ^ (k + 1) * R (r : ℂ)‖ := by
        have hsub := norm_sub_norm_le (a * (r : ℂ) ^ k) (-((r : ℂ) ^ (k + 1) * R (r : ℂ)))
        rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at hsub
        have hrb := hRbd r hr_pos hr_r0
        have hm := mul_le_mul_of_nonneg_left hrb (pow_nonneg hr_pos.le (k + 1))
        linarith
      have hr5 : r ^ 5 ≤ r ^ (k + 1) := pow_le_pow_of_le_one hr_pos.le hr_1 (by omega)
      have h2 : ‖a‖ * r ^ k ≤ (CR + M + M5) * r ^ (k + 1) := by
        have h3 := mul_le_mul_of_nonneg_left hr5 (show 0 ≤ M + M5 by linarith)
        linarith
      rw [pow_succ] at h2
      have h3 : ‖a‖ ≤ (CR + M + M5) * r := by
        have hrk : 0 < r ^ k := pow_pos hr_pos k
        nlinarith
      have h4 : (CR + M + M5) * r ≤ ‖a‖ / 2 := by
        have hpos : 0 < 2 * (CR + M + M5 + 1) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hr_small (show 0 ≤ CR + M + M5 by linarith)
        have hlt : (CR + M + M5) * (‖a‖ / (2 * (CR + M + M5 + 1))) ≤ ‖a‖ / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num)]
          nlinarith
        linarith
      linarith
    have hd1 : d1 = 0 := hstep 1 d1 (fun w => d2 + d3 * w + d4 * w ^ 2)
      (fun r hr hrr0 => by
        have := hbd (r : ℂ) (by simpa [abs_of_pos hr] using hrr0)
        simp only [zero_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at this
        convert this using 2; ring)
      ⟨‖d2‖ + ‖d3‖ * r₀ + ‖d4‖ * r₀ ^ 2, by positivity, fun r hr hrr0 => by
        have t1 := norm_add_le (d2 + d3 * (r : ℂ)) (d4 * (r : ℂ) ^ 2)
        have t2 := norm_add_le d2 (d3 * (r : ℂ))
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at t1 t2
        have hr2 : r ^ 2 ≤ r₀ ^ 2 := by nlinarith only [hr, hrr0]
        nlinarith only [t1, t2, hr, hrr0, hr2, norm_nonneg d3, norm_nonneg d4]⟩ (by decide)
    subst hd1
    have hd2 : d2 = 0 := hstep 2 d2 (fun w => d3 + d4 * w)
      (fun r hr hrr0 => by
        have := hbd (r : ℂ) (by simpa [abs_of_pos hr] using hrr0)
        simp only [zero_add, zero_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at this
        convert this using 2; ring)
      ⟨‖d3‖ + ‖d4‖ * r₀, by positivity, fun r hr hrr0 => by
        have t := norm_add_le d3 (d4 * (r : ℂ))
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at t
        nlinarith only [t, hr, hrr0, norm_nonneg d4]⟩ (by decide)
    subst hd2
    have hd3 : d3 = 0 := hstep 3 d3 (fun _ => d4)
      (fun r hr hrr0 => by
        have := hbd (r : ℂ) (by simpa [abs_of_pos hr] using hrr0)
        simp only [zero_add, zero_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at this
        convert this using 2; ring)
      ⟨‖d4‖, norm_nonneg _, fun _ _ _ => le_rfl⟩ (by decide)
    subst hd3
    have hd4 : d4 = 0 := hstep 4 d4 (fun _ => 0)
      (fun r hr hrr0 => by
        have := hbd (r : ℂ) (by simpa [abs_of_pos hr] using hrr0)
        simp only [zero_add, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr] at this
        simpa only [mul_zero, add_zero] using this)
      ⟨0, le_rfl, fun _ _ _ => by simp⟩ (by decide)
    exact ⟨rfl, rfl, rfl, rfl, hd4⟩
  have hdiffs : F 0 - expTaylorCoeff L 0 = 0 ∧ g1 0 - expTaylorCoeff L 1 = 0 ∧
      g2 0 - expTaylorCoeff L 2 = 0 ∧ g3 0 - expTaylorCoeff L 3 = 0 ∧
      g4 0 - expTaylorCoeff L 4 = 0 := by
    refine hpoly_zero _ _ _ _ _ fun w hw => ?_
    have h1 : (F 0 - expTaylorCoeff L 0) + (g1 0 - expTaylorCoeff L 1) * w +
        (g2 0 - expTaylorCoeff L 2) * w ^ 2 + (g3 0 - expTaylorCoeff L 3) * w ^ 3 +
        (g4 0 - expTaylorCoeff L 4) * w ^ 4 =
        (F w - (expTaylorCoeff L 0 + expTaylorCoeff L 1 * w + expTaylorCoeff L 2 * w ^ 2 +
          expTaylorCoeff L 3 * w ^ 3 + expTaylorCoeff L 4 * w ^ 4)) - w ^ 5 * g5 w := by
      rw [hdec w]; ring
    rw [h1]
    have htri := norm_sub_le (F w - (expTaylorCoeff L 0 + expTaylorCoeff L 1 * w + expTaylorCoeff L 2 * w ^ 2 +
      expTaylorCoeff L 3 * w ^ 3 + expTaylorCoeff L 4 * w ^ 4)) (w ^ 5 * g5 w)
    rw [norm_mul, norm_pow] at htri
    have hb1 := hMO w hw
    have hb2 := hM5 w hw
    have hm2 := mul_le_mul_of_nonneg_left hb2 (pow_nonneg (norm_nonneg w) 5)
    linarith
  have hc0 : F 0 = expTaylorCoeff L 0 := sub_eq_zero.mp hdiffs.1
  have hc1 : g1 0 = expTaylorCoeff L 1 := sub_eq_zero.mp hdiffs.2.1
  have hc2 : g2 0 = expTaylorCoeff L 2 := sub_eq_zero.mp hdiffs.2.2.1
  have hc3 : g3 0 = expTaylorCoeff L 3 := sub_eq_zero.mp hdiffs.2.2.2.1
  have hc4 : g4 0 = expTaylorCoeff L 4 := sub_eq_zero.mp hdiffs.2.2.2.2
  -- Extract the requested truncation `m ∈ {1, 2, 3, 4, 5}`
  interval_cases m
  · refine ⟨g1, hd1, fun w => ?_⟩
    change F w = (∑ j : Fin 1, expTaylorCoeff L j * w ^ (j : ℕ)) + w ^ 1 * g1 w
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, pow_one, ← hc0]
    exact e1 w
  · refine ⟨g2, hd2, fun w => ?_⟩
    change F w = (∑ j : Fin 2, expTaylorCoeff L j * w ^ (j : ℕ)) + w ^ 2 * g2 w
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, ← hc0, ← hc1]
    rw [e1 w, e2 w]; ring
  · refine ⟨g3, hd3, fun w => ?_⟩
    change F w = (∑ j : Fin 3, expTaylorCoeff L j * w ^ (j : ℕ)) + w ^ 3 * g3 w
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      mul_one, ← hc0, ← hc1, ← hc2]
    rw [e1 w, e2 w, e3 w]; ring
  · refine ⟨g4, hd4, fun w => ?_⟩
    change F w = (∑ j : Fin 4, expTaylorCoeff L j * w ^ (j : ℕ)) + w ^ 4 * g4 w
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, h3,
      pow_zero, pow_one, mul_one, ← hc0, ← hc1, ← hc2, ← hc3]
    rw [e1 w, e2 w, e3 w, e4 w]; ring
  · refine ⟨g5, hd5, fun w => ?_⟩
    change F w = (∑ j : Fin 5, expTaylorCoeff L j * w ^ (j : ℕ)) + w ^ 5 * g5 w
    have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, h3, h4,
      pow_zero, pow_one, mul_one, ← hc0, ← hc1, ← hc2, ← hc3, ← hc4]
    rw [hdec w]

private lemma model_pole_integral_asymp (m : ℕ) (hm1 : 1 ≤ m) (hm5 : m ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 2 ≤ t →
      let L := Real.log (t / (2 * Real.pi))
      ‖(1 / ((2 * Real.pi : ℝ) : ℂ)) *
        (∫ v : ℝ, (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((1 / 4 : ℂ) + (v : ℂ) * Complex.I))) *
          Complex.exp (((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
          ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m) -
        expTaylorCoeff L (m - 1)‖ ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  let I0 : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / 2)
  have hI0 : 0 ≤ I0 := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨4 ^ m * Real.sqrt (2 * Real.pi) * 2 * (I0 + 1) / (2 * Real.pi), by positivity, ?_⟩
  intro t ht
  dsimp only
  have ht0 : 0 < t := by linarith
  have htp_pos : 0 < t / (2 * Real.pi) := by positivity
  let L : ℝ := Real.log (t / (2 * Real.pi))
  let F : ℂ → ℂ := fun w => Complex.exp (2 * (L : ℂ) * w) * Complex.exp (w ^ 2)
  have hF_cpow : ∀ w : ℂ, (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * Complex.exp (w ^ 2) = F w := by
    intro w
    dsimp only [F, L]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr htp_pos.ne'),
      ← Complex.ofReal_log htp_pos.le]
    congr 2; ring
  obtain ⟨G, hG, hFtay⟩ := exp_2Lw_sq_taylor L m hm1 hm5
  -- Bound `‖F(x + iv)‖ ≤ D / (1 + v^2)` on `x ∈ [-1/4, 1/4]`
  let D : ℝ := 4 * max ((t / (2 * Real.pi)) ^ (1 / 2 : ℝ)) ((t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hFbd : ∀ x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), ∀ v : ℝ,
      ‖F ((x : ℂ) + (v : ℂ) * Complex.I)‖ ≤ D / (1 + v ^ 2) := by
    intro x hx v
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (2 * (L : ℂ) * ((x : ℂ) + (v : ℂ) * Complex.I)).re = 2 * L * x := by simp
    have hre2 : (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2).re = x ^ 2 - v ^ 2 := by simp [pow_two]
    rw [hre1, hre2]
    have hexp1 : Real.exp (2 * L * x) = (t / (2 * Real.pi)) ^ (2 * x) := by
      rw [Real.rpow_def_of_pos htp_pos]; congr 1; dsimp [L]; ring
    have hpow_le : (t / (2 * Real.pi)) ^ (2 * x) ≤
        max ((t / (2 * Real.pi)) ^ (1 / 2 : ℝ)) ((t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) := by
      rcases le_total 1 (t / (2 * Real.pi)) with h1 | h1
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hx.2])) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge htp_pos h1 (by linarith [hx.1])) (le_max_right _ _)
    have hexp2 : Real.exp (x ^ 2 - v ^ 2) ≤ 4 / (1 + v ^ 2) := by
      have hx2 : x ^ 2 ≤ 1 / 16 := by nlinarith [hx.1, hx.2]
      have h16 : Real.exp (x ^ 2) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.exp_le_exp.mpr (by linarith)).trans hlt
      have hgauss : Real.exp (-v ^ 2) ≤ 2 / (1 + v ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := Real.add_one_le_exp (v ^ 2)
        have h2 : Real.exp (-v ^ 2) * Real.exp (v ^ 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have h3 : (1 + v ^ 2) * Real.exp (-v ^ 2) ≤ 2 * (Real.exp (v ^ 2) * Real.exp (-v ^ 2)) := by
          nlinarith [Real.exp_pos (-v ^ 2)]
        linarith [mul_comm (Real.exp (v ^ 2)) (Real.exp (-v ^ 2))]
      rw [sub_eq_add_neg, Real.exp_add]
      calc Real.exp (x ^ 2) * Real.exp (-v ^ 2) ≤ 2 * (2 / (1 + v ^ 2)) :=
            mul_le_mul h16 hgauss (Real.exp_pos _).le (by norm_num)
        _ = 4 / (1 + v ^ 2) := by ring
    rw [hexp1]
    calc (t / (2 * Real.pi)) ^ (2 * x) * Real.exp (x ^ 2 - v ^ 2)
        ≤ max ((t / (2 * Real.pi)) ^ (1 / 2 : ℝ)) ((t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) * (4 / (1 + v ^ 2)) :=
          mul_le_mul hpow_le hexp2 (Real.exp_pos _).le (by positivity)
      _ = D / (1 + v ^ 2) := by dsimp [D]; ring
  have hshift := vertical_pole_shift hm1 (fun j : Fin m => expTaylorCoeff L j) hG hFtay
    (c := 1 / 4) (by norm_num) hD hFbd
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hshift
  -- Rewrite LHS using `hshift`: `(1/(2π)) * I_right - coeff = (1/(2π)) * I_left`
  have hlhs_eq :
      (1 / ((2 * Real.pi : ℝ) : ℂ)) *
        (∫ v : ℝ, (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((1 / 4 : ℂ) + (v : ℂ) * Complex.I))) *
          Complex.exp (((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
          ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m) -
        expTaylorCoeff L (m - 1) =
      (1 / ((2 * Real.pi : ℝ) : ℂ)) *
        (∫ v : ℝ, F (-(1 / 4 : ℂ) + (v : ℂ) * Complex.I) /
          (-(1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m) := by
    have hcongr : (∫ v : ℝ, (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((1 / 4 : ℂ) + (v : ℂ) * Complex.I))) *
          Complex.exp (((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
          ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m) =
        ∫ v : ℝ, F ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) / ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      rw [hF_cpow]
    rw [hcongr]
    have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hsh : (∫ v : ℝ, F ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) / ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m) =
        (∫ v : ℝ, F (-(1 / 4 : ℂ) + (v : ℂ) * Complex.I) / (-(1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m) +
        ((2 * Real.pi : ℝ) : ℂ) * expTaylorCoeff L (m - 1) := by
      push_cast; linear_combination hshift
    rw [hsh, mul_add]
    have hmul : (1 / ((2 * Real.pi : ℝ) : ℂ)) * (((2 * Real.pi : ℝ) : ℂ) * expTaylorCoeff L (m - 1)) =
        expTaylorCoeff L (m - 1) := by
      rw [← mul_assoc, one_div_mul_cancel hpi_ne, one_mul]
    rw [hmul, add_sub_cancel_right]
  rw [hlhs_eq, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  -- Bound the shifted integral on `Re w = -1/4`
  have hleft_bd : ‖∫ v : ℝ, F (-(1 / 4 : ℂ) + (v : ℂ) * Complex.I) /
        (-(1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m‖ ≤
      4 ^ m * Real.sqrt (2 * Real.pi) * 2 * I0 * t ^ (-(1 / 2 : ℝ)) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hdom : Integrable (fun v : ℝ => (4 ^ m * Real.sqrt (2 * Real.pi) * 2 * t ^ (-(1 / 2 : ℝ))) *
        Real.exp (-v ^ 2 / 2)) := integrable_exp_neg_half_sq.const_mul _
    refine (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hdom (Filter.Eventually.of_forall fun v => ?_)).trans_eq ?_
    · dsimp only [F]
      rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_exp, norm_pow]
      have hre1 : (2 * (L : ℂ) * (-(1 / 4 : ℂ) + (v : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) * L := by
        simp; ring
      have hre2 : ((-(1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ 2).re = 1 / 16 - v ^ 2 := by
        simp [pow_two]; norm_num
      rw [hre1, hre2]
      have hexp1 : Real.exp (-(1 / 2 : ℝ) * L) = Real.sqrt (2 * Real.pi) * t ^ (-(1 / 2 : ℝ)) := by
        rw [show -(1 / 2 : ℝ) * L = Real.log (t / (2 * Real.pi)) * (-(1 / 2 : ℝ)) by dsimp [L]; ring,
          ← Real.rpow_def_of_pos htp_pos, Real.div_rpow ht0.le (by positivity),
          Real.rpow_neg (show (0 : ℝ) ≤ 2 * Real.pi by positivity), div_inv_eq_mul,
          ← Real.sqrt_eq_rpow]
        ring
      have hden : (1 / 4 : ℝ) ≤ ‖-(1 / 4 : ℂ) + (v : ℂ) * Complex.I‖ := by
        have := Complex.abs_re_le_norm (-(1 / 4 : ℂ) + (v : ℂ) * Complex.I)
        simp at this; linarith
      have hden_pow : (1 / 4 : ℝ) ^ m ≤ ‖-(1 / 4 : ℂ) + (v : ℂ) * Complex.I‖ ^ m :=
        pow_le_pow_left₀ (by norm_num) hden m
      have hexp2 : Real.exp (1 / 16 - v ^ 2) ≤ 2 * Real.exp (-v ^ 2 / 2) := by
        rw [show (1 / 16 : ℝ) - v ^ 2 = (1 / 16 - v ^ 2 / 2) + (-v ^ 2 / 2) by ring, Real.exp_add]
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
        have h16 : Real.exp (1 / 16 - v ^ 2 / 2) ≤ 2 :=
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg v])).trans hlt
        exact mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
      rw [hexp1]
      calc Real.sqrt (2 * Real.pi) * t ^ (-(1 / 2 : ℝ)) * Real.exp (1 / 16 - v ^ 2) /
            ‖-(1 / 4 : ℂ) + (v : ℂ) * Complex.I‖ ^ m
          ≤ (Real.sqrt (2 * Real.pi) * t ^ (-(1 / 2 : ℝ)) * (2 * Real.exp (-v ^ 2 / 2))) / (1 / 4 : ℝ) ^ m :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp2 (by positivity))
              (by positivity) hden_pow
        _ = 4 ^ m * Real.sqrt (2 * Real.pi) * 2 * t ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / 2) := by
            rw [one_div (4 : ℝ), inv_pow, div_inv_eq_mul]; ring
    · rw [MeasureTheory.integral_const_mul]; dsimp [I0]; ring
  calc 1 / (2 * Real.pi) * ‖∫ v : ℝ, _‖
      ≤ 1 / (2 * Real.pi) * (4 ^ m * Real.sqrt (2 * Real.pi) * 2 * I0 * t ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hleft_bd (by positivity)
    _ ≤ 1 / (2 * Real.pi) * (4 ^ m * Real.sqrt (2 * Real.pi) * 2 * (I0 + 1) * t ^ (-(1 / 2 : ℝ))) := by
        gcongr; linarith
    _ = 4 ^ m * Real.sqrt (2 * Real.pi) * 2 * (I0 + 1) / (2 * Real.pi) * t ^ (-(1 / 2 : ℝ)) := by ring

/-! ### 6. Main theorem: `diagSum_asymp` -/

private lemma shift_G4_pole_to_quarter (m : ℕ) (_hm : 1 ≤ m) {t : ℝ} (ht : 2 ≤ t) :
    (∫ v : ℝ, G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ m) =
      ∫ v : ℝ, G4 t ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m := by
  let F : ℂ → ℂ := fun w => G4 t w * Complex.exp (w ^ 2) / w ^ m
  have hFdiff : DifferentiableOn ℂ F {w : ℂ | w.re ∈ Icc (1 / 4 : ℝ) 1} := by
    intro w hw
    have hw_pos : 0 < w.re := by linarith [hw.1]
    have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hw_pos; exact lt_irrefl 0 hw_pos
    have h1 : DifferentiableAt ℂ (fun u => G4 t u) w := differentiableAt_G4 t (by linarith)
    have h2 : DifferentiableAt ℂ (fun u => Complex.exp (u ^ 2)) w :=
      Complex.differentiableAt_exp.comp w (differentiableAt_id.fun_pow 2)
    have h3 : DifferentiableAt ℂ (fun u => u ^ m) w := differentiableAt_id.fun_pow m
    exact ((h1.fun_mul h2).fun_div h3 (pow_ne_zero m hw0)).differentiableWithinAt
  obtain ⟨K, hK, hbd⟩ := norm_G4_exp_strip_le (a := 1 / 4) (b := 1) (by norm_num) (by norm_num)
  let D : ℝ := 2 * K * t ^ 2 * 4 ^ m
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hshift := integral_verticalLine_eq_of_strip (F := F) (a := 1 / 4) (b := 1) (by norm_num)
    hFdiff hD (fun x hx v => by
      have hden : (1 / 4 : ℝ) ≤ ‖(x : ℂ) + (v : ℂ) * Complex.I‖ := by
        have := Complex.abs_re_le_norm ((x : ℂ) + (v : ℂ) * Complex.I)
        simp at this; linarith [hx.1, le_abs_self x]
      have hden_m : (1 / 4 : ℝ) ^ m ≤ ‖(x : ℂ) + (v : ℂ) * Complex.I‖ ^ m :=
        pow_le_pow_left₀ (by norm_num) hden m
      have htpow : t ^ (2 * x) ≤ t ^ 2 := by
        rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hx.2])
      have hgauss : Real.exp (-v ^ 2 / 2) ≤ 2 / (1 + v ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := Real.add_one_le_exp (v ^ 2 / 2)
        have h2 : Real.exp (-v ^ 2 / 2) * Real.exp (v ^ 2 / 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have h3 : (1 + v ^ 2) * Real.exp (-v ^ 2 / 2) ≤ 2 * (Real.exp (v ^ 2 / 2) * Real.exp (-v ^ 2 / 2)) := by
          nlinarith [Real.exp_pos (-v ^ 2 / 2)]
        linarith [mul_comm (Real.exp (v ^ 2 / 2)) (Real.exp (-v ^ 2 / 2))]
      dsimp only [F]; rw [norm_div, norm_pow]
      calc ‖G4 t ((x : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2)‖ /
            ‖(x : ℂ) + (v : ℂ) * Complex.I‖ ^ m
          ≤ (K * t ^ (2 * x) * Real.exp (-v ^ 2 / 2)) / (1 / 4 : ℝ) ^ m :=
            div_le_div₀ (by positivity) (hbd (v := v) ht hx) (by positivity) hden_m
        _ ≤ (K * t ^ 2 * (2 / (1 + v ^ 2))) / (1 / 4 : ℝ) ^ m := by
            gcongr
        _ = D / (1 + v ^ 2) := by dsimp [D]; rw [one_div (4 : ℝ), inv_pow, div_inv_eq_mul]; ring)
  simpa only [F, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] using hshift.symm

private lemma psi5_piece_bound {σ : ℝ} (hσ : -(1 / 4 : ℝ) < σ) (hσ0 : σ ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 2 ≤ t →
      ‖(1 / ((2 * Real.pi : ℝ) : ℂ)) *
        ∫ v : ℝ, G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
          psi5 ((1 : ℂ) + (v : ℂ) * Complex.I)‖ ≤ C * t ^ (2 * σ) := by
  obtain ⟨K, hK, hGbd⟩ := norm_G4_exp_strip_le (a := σ) (b := 1) (by linarith) (by linarith)
  obtain ⟨Cp, hCp, hPbd⟩ := norm_psi5_strip_le hσ (by linarith)
  -- Polynomial times Gaussian bound: `(1 + |v|)^8 * exp(-v^2/4) ≤ 10^6`
  have hpoly8 : ∃ M8 : ℝ, 0 < M8 ∧ ∀ v : ℝ, (1 + |v|) ^ 8 * Real.exp (-v ^ 2 / 4) ≤ M8 := by
    refine ⟨(4 : ℝ) ^ 9 * (Nat.factorial 4 : ℝ), by positivity, fun v => ?_⟩
    have h4 : (v ^ 2 / 4) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (v ^ 2 / 4) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ v ^ 2 / 4 by positivity) 5
      have hterm : (v ^ 2 / 4) ^ 4 / (Nat.factorial 4 : ℝ) ≤
          ∑ k ∈ Finset.range 5, (v ^ 2 / 4) ^ k / (Nat.factorial k : ℝ) :=
        Finset.single_le_sum (f := fun k : ℕ => (v ^ 2 / 4) ^ k / (Nat.factorial k : ℝ))
          (fun k _ => by positivity) (Finset.mem_range.mpr (by decide))
      linarith
    have h0 : (1 : ℝ) ≤ Real.exp (v ^ 2 / 4) := Real.one_le_exp (by positivity)
    have hpow8 : (1 + |v|) ^ 8 ≤ 2 ^ 8 * (1 + v ^ 8) := by
      have h1 : 1 + |v| ≤ 2 * max 1 |v| := by
        have := le_max_left (1 : ℝ) |v|; have := le_max_right (1 : ℝ) |v|; linarith
      have h2 : (1 + |v|) ^ 8 ≤ (2 * max 1 |v|) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
      rw [mul_pow] at h2
      have h3 : (max 1 |v|) ^ 8 ≤ 1 + v ^ 8 := by
        rcases le_total 1 |v| with h | h
        · rw [max_eq_right h, show |v| ^ 8 = (|v| ^ 2) ^ 4 by ring, sq_abs]; nlinarith [pow_nonneg (sq_nonneg v) 4]
        · rw [max_eq_left h, one_pow]; nlinarith [pow_nonneg (sq_nonneg v) 4]
      nlinarith
    have hv8 : v ^ 8 = 4 ^ 4 * (v ^ 2 / 4) ^ 4 := by ring
    have hbound_e : (1 + |v|) ^ 8 ≤ (4 : ℝ) ^ 9 * (Nat.factorial 4 : ℝ) * Real.exp (v ^ 2 / 4) := by
      rw [hv8] at hpow8
      have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      have h4' : (v ^ 2 / 4) ^ 4 ≤ 24 * Real.exp (v ^ 2 / 4) := by rw [hfac] at h4; linarith
      rw [hfac]; nlinarith [Real.exp_pos (v ^ 2 / 4)]
    have hinv : Real.exp (-v ^ 2 / 4) * Real.exp (v ^ 2 / 4) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hmul := mul_le_mul_of_nonneg_right hbound_e (Real.exp_pos (-v ^ 2 / 4)).le
    calc (1 + |v|) ^ 8 * Real.exp (-v ^ 2 / 4)
        ≤ (4 : ℝ) ^ 9 * (Nat.factorial 4 : ℝ) * Real.exp (v ^ 2 / 4) * Real.exp (-v ^ 2 / 4) := hmul
      _ = (4 : ℝ) ^ 9 * (Nat.factorial 4 : ℝ) * (Real.exp (-v ^ 2 / 4) * Real.exp (v ^ 2 / 4)) := by ring
      _ = (4 : ℝ) ^ 9 * (Nat.factorial 4 : ℝ) := by rw [hinv, mul_one]
  obtain ⟨M8, hM8, hpoly8_bd⟩ := hpoly8
  let I4 : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / 4)
  have hI4_int : Integrable (fun v : ℝ => Real.exp (-v ^ 2 / 4)) := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
    have heq : (fun v : ℝ => Real.exp (-v ^ 2 / 4)) = fun v => Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
      ext v; congr 1; ring
    rw [heq]; exact h
  have hI4_nn : 0 ≤ I4 := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨K * Cp * M8 * (I4 + 1) / (2 * Real.pi), by positivity, ?_⟩
  intro t ht
  have ht0 : 0 < t := by linarith
  let F : ℂ → ℂ := fun w => G4 t w * Complex.exp (w ^ 2) * psi5 w
  have hFdiff : DifferentiableOn ℂ F {w : ℂ | w.re ∈ Icc σ 1} := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun u => G4 t u) w := differentiableAt_G4 t (by linarith [hw.1])
    have h2 : DifferentiableAt ℂ (fun u => Complex.exp (u ^ 2)) w :=
      Complex.differentiableAt_exp.comp w (differentiableAt_id.fun_pow 2)
    have h3 : DifferentiableAt ℂ psi5 w :=
      (analyticOnNhd_psi5 w (lt_of_lt_of_le hσ hw.1)).differentiableAt
    exact ((h1.fun_mul h2).fun_mul h3).differentiableWithinAt
  let D : ℝ := 4 * K * Cp * M8 * t ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hshift := integral_verticalLine_eq_of_strip (F := F) (a := σ) (b := 1) (by linarith)
    hFdiff hD (fun x hx v => by
      dsimp only [F]; rw [norm_mul]
      have hG := hGbd (v := v) ht hx
      have hP := hPbd x hx v
      have htpow : t ^ (2 * x) ≤ t ^ 2 := by
        rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hx.2])
      have hsplit : Real.exp (-v ^ 2 / 2) = Real.exp (-v ^ 2 / 4) * Real.exp (-v ^ 2 / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      have hgauss : Real.exp (-v ^ 2 / 4) ≤ 4 / (1 + v ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := Real.add_one_le_exp (v ^ 2 / 4)
        have h2 : Real.exp (-v ^ 2 / 4) * Real.exp (v ^ 2 / 4) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have h3 : (1 + v ^ 2) * Real.exp (-v ^ 2 / 4) ≤ 4 * (Real.exp (v ^ 2 / 4) * Real.exp (-v ^ 2 / 4)) := by
          nlinarith [Real.exp_pos (-v ^ 2 / 4)]
        linarith [mul_comm (Real.exp (v ^ 2 / 4)) (Real.exp (-v ^ 2 / 4))]
      calc ‖G4 t ((x : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2)‖ *
            ‖psi5 ((x : ℂ) + (v : ℂ) * Complex.I)‖
          ≤ (K * t ^ (2 * x) * Real.exp (-v ^ 2 / 2)) * (Cp * (1 + |v|) ^ 8) :=
            mul_le_mul hG hP (norm_nonneg _) (by positivity)
        _ = K * Cp * t ^ (2 * x) * ((1 + |v|) ^ 8 * Real.exp (-v ^ 2 / 4)) * Real.exp (-v ^ 2 / 4) := by
            rw [hsplit]; ring
        _ ≤ K * Cp * t ^ 2 * M8 * (4 / (1 + v ^ 2)) := by
            have h1 := mul_le_mul_of_nonneg_left htpow (by positivity : 0 ≤ K * Cp)
            have h2 := mul_le_mul h1 (hpoly8_bd v) (by positivity) (by positivity)
            exact mul_le_mul h2 hgauss (Real.exp_pos _).le (by positivity)
        _ = D / (1 + v ^ 2) := by dsimp [D]; ring)
  simp only [F, Complex.ofReal_one] at hshift
  rw [← hshift, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hint_bd : ‖∫ v : ℝ, G4 t ((σ : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((σ : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
        psi5 ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      K * Cp * M8 * I4 * t ^ (2 * σ) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hI4_int.const_mul (K * Cp * M8 * t ^ (2 * σ))) (Filter.Eventually.of_forall fun v => ?_)).trans_eq ?_
    · dsimp only
      rw [norm_mul]
      have hG := hGbd (v := v) ht ⟨le_rfl, by linarith⟩
      have hP := hPbd σ ⟨le_rfl, by linarith⟩ v
      have hsplit : Real.exp (-v ^ 2 / 2) = Real.exp (-v ^ 2 / 4) * Real.exp (-v ^ 2 / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖G4 t ((σ : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((σ : ℂ) + (v : ℂ) * Complex.I) ^ 2)‖ *
            ‖psi5 ((σ : ℂ) + (v : ℂ) * Complex.I)‖
          ≤ (K * t ^ (2 * σ) * Real.exp (-v ^ 2 / 2)) * (Cp * (1 + |v|) ^ 8) :=
            mul_le_mul hG hP (norm_nonneg _) (by positivity)
        _ = K * Cp * t ^ (2 * σ) * ((1 + |v|) ^ 8 * Real.exp (-v ^ 2 / 4)) * Real.exp (-v ^ 2 / 4) := by
            rw [hsplit]; ring
        _ ≤ K * Cp * t ^ (2 * σ) * M8 * Real.exp (-v ^ 2 / 4) := by
            gcongr; exact hpoly8_bd v
        _ = K * Cp * M8 * t ^ (2 * σ) * Real.exp (-v ^ 2 / 4) := by ring
    · rw [MeasureTheory.integral_const_mul]; dsimp [I4]; ring
  calc 1 / (2 * Real.pi) * ‖∫ v : ℝ, _‖
      ≤ 1 / (2 * Real.pi) * (K * Cp * M8 * I4 * t ^ (2 * σ)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ ≤ 1 / (2 * Real.pi) * (K * Cp * M8 * (I4 + 1) * t ^ (2 * σ)) := by gcongr; linarith
    _ = K * Cp * M8 * (I4 + 1) / (2 * Real.pi) * t ^ (2 * σ) := by ring

private lemma G4_pole_integral_asymp (m : ℕ) (hm1 : 1 ≤ m) (hm5 : m ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 2 ≤ t →
      let L := Real.log (t / (2 * Real.pi))
      ‖(1 / ((2 * Real.pi : ℝ) : ℂ)) *
        (∫ v : ℝ, G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
          ((1 : ℂ) + (v : ℂ) * Complex.I) ^ m) -
        expTaylorCoeff L (m - 1)‖ ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C1, hC1, hmod⟩ := model_pole_integral_asymp m hm1 hm5
  obtain ⟨Kst, hKst, hst⟩ := norm_G4_sub_asymptotic_quarter
  let I4 : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / 4)
  have hI4_int : Integrable (fun v : ℝ => Real.exp (-v ^ 2 / 4)) := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
    have heq : (fun v : ℝ => Real.exp (-v ^ 2 / 4)) = fun v => Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
      ext v; congr 1; ring
    rw [heq]; exact h
  have hI4_nn : 0 ≤ I4 := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨C1 + 4 ^ m * Kst * (I4 + 1) / (2 * Real.pi), by positivity, ?_⟩
  intro t ht
  dsimp only
  have ht0 : 0 < t := by linarith
  rw [shift_G4_pole_to_quarter m hm1 ht]
  let f1 : ℝ → ℂ := fun v => G4 t ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) *
    Complex.exp (((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m
  let f2 : ℝ → ℂ := fun v => (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((1 / 4 : ℂ) + (v : ℂ) * Complex.I))) *
    Complex.exp (((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m
  have hf1_int : Integrable f1 := by
    obtain ⟨Kg, _, hGbd⟩ := norm_G4_exp_strip_le (a := 1 / 4) (b := 1 / 4) (by norm_num) le_rfl
    have hcont : Continuous f1 := by
      have hw : Continuous (fun v : ℝ => (1 / 4 : ℂ) + (v : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hG : Continuous (fun v : ℝ => G4 t ((1 / 4 : ℂ) + (v : ℂ) * Complex.I)) :=
        continuous_iff_continuousAt.mpr fun v =>
          (differentiableAt_G4 t (by simp; norm_num)).continuousAt.comp hw.continuousAt
      have hne : ∀ v : ℝ, ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m ≠ 0 := fun v =>
        pow_ne_zero m (fun h => by have := congrArg Complex.re h; simp at this)
      exact (hG.mul (Complex.continuous_exp.comp (hw.pow 2))).div (hw.pow m) hne
    refine (integrable_exp_neg_half_sq.const_mul (4 ^ m * Kg * t ^ (1 / 2 : ℝ))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [f1]; rw [norm_div, norm_pow]
    have hden : (1 / 4 : ℝ) ^ m ≤ ‖(1 / 4 : ℂ) + (v : ℂ) * Complex.I‖ ^ m :=
      pow_le_pow_left₀ (by norm_num) (by have := Complex.abs_re_le_norm ((1 / 4 : ℂ) + (v : ℂ) * Complex.I); simp at this; linarith) m
    have hG := hGbd (t := t) (x := 1 / 4) (v := v) ht ⟨le_rfl, le_rfl⟩
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num] at hG
    calc ‖G4 t _ * Complex.exp _‖ / ‖(1 / 4 : ℂ) + (v : ℂ) * Complex.I‖ ^ m
        ≤ (Kg * t ^ (1 / 2 : ℝ) * Real.exp (-v ^ 2 / 2)) / (1 / 4 : ℝ) ^ m :=
          div_le_div₀ (by positivity) hG (by positivity) hden
      _ = 4 ^ m * Kg * t ^ (1 / 2 : ℝ) * Real.exp (-v ^ 2 / 2) := by rw [one_div (4 : ℝ), inv_pow, div_inv_eq_mul]; ring
  have hf2_int : Integrable f2 := by
    have hcont : Continuous f2 := by
      have hw : Continuous (fun v : ℝ => (1 / 4 : ℂ) + (v : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hcp : Continuous (fun v : ℝ => (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((1 / 4 : ℂ) + (v : ℂ) * Complex.I)))) :=
        Continuous.const_cpow (continuous_const.mul hw) (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
      have hne : ∀ v : ℝ, ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m ≠ 0 := fun v =>
        pow_ne_zero m (fun h => by have := congrArg Complex.re h; simp at this)
      exact (hcp.mul (Complex.continuous_exp.comp (hw.pow 2))).div (hw.pow m) hne
    refine (integrable_exp_neg_half_sq.const_mul (4 ^ m * 2 * t ^ (1 / 2 : ℝ))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [f2]; rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.norm_exp, norm_pow]
    have hre1 : (2 * ((1 / 4 : ℂ) + (v : ℂ) * Complex.I)).re = 1 / 2 := by simp; norm_num
    have hre2 : (((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ 2).re = 1 / 16 - v ^ 2 := by simp [pow_two]; norm_num
    rw [hre1, hre2]
    have hden : (1 / 4 : ℝ) ^ m ≤ ‖(1 / 4 : ℂ) + (v : ℂ) * Complex.I‖ ^ m :=
      pow_le_pow_left₀ (by norm_num) (by have := Complex.abs_re_le_norm ((1 / 4 : ℂ) + (v : ℂ) * Complex.I); simp at this; linarith) m
    have hpi : (t / (2 * Real.pi)) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (div_le_self ht0.le (by linarith [Real.two_le_pi])) (by norm_num)
    have hexp2 : Real.exp (1 / 16 - v ^ 2) ≤ 2 * Real.exp (-v ^ 2 / 2) := by
      rw [show (1 / 16 : ℝ) - v ^ 2 = (1 / 16 - v ^ 2 / 2) + (-v ^ 2 / 2) by ring, Real.exp_add]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
      have h16 : Real.exp (1 / 16 - v ^ 2 / 2) ≤ 2 :=
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg v])).trans hlt
      exact mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
    calc (t / (2 * Real.pi)) ^ (1 / 2 : ℝ) * Real.exp (1 / 16 - v ^ 2) /
          ‖(1 / 4 : ℂ) + (v : ℂ) * Complex.I‖ ^ m
        ≤ (t ^ (1 / 2 : ℝ) * (2 * Real.exp (-v ^ 2 / 2))) / (1 / 4 : ℝ) ^ m :=
          div_le_div₀ (by positivity) (mul_le_mul hpi hexp2 (Real.exp_pos _).le (by positivity))
            (by positivity) hden
      _ = 4 ^ m * 2 * t ^ (1 / 2 : ℝ) * Real.exp (-v ^ 2 / 2) := by rw [one_div (4 : ℝ), inv_pow, div_inv_eq_mul]; ring
  have hdiff_bd : ‖(1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, f1 v) -
        (1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, f2 v)‖ ≤
      4 ^ m * Kst * (I4 + 1) / (2 * Real.pi) * t ^ (-(1 / 2 : ℝ)) := by
    rw [← mul_sub, ← MeasureTheory.integral_sub hf1_int hf2_int, norm_mul, norm_div, norm_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hint_le : ‖∫ v : ℝ, (f1 v - f2 v)‖ ≤ 4 ^ m * Kst * I4 * t ^ (-(1 / 2 : ℝ)) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hI4_int.const_mul (4 ^ m * Kst * t ^ (-(1 / 2 : ℝ)))) (Filter.Eventually.of_forall fun v => ?_)).trans_eq ?_
      · dsimp only
        have heq : f1 v - f2 v =
            (G4 t ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) -
              (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((1 / 4 : ℂ) + (v : ℂ) * Complex.I)))) *
              Complex.exp (((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
              ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ m := by dsimp [f1, f2]; ring
        rw [heq, norm_div, norm_pow]
        have hden : (1 / 4 : ℝ) ^ m ≤ ‖(1 / 4 : ℂ) + (v : ℂ) * Complex.I‖ ^ m :=
          pow_le_pow_left₀ (by norm_num) (by have := Complex.abs_re_le_norm ((1 / 4 : ℂ) + (v : ℂ) * Complex.I); simp at this; linarith) m
        calc ‖(G4 t _ - _) * Complex.exp _‖ / ‖(1 / 4 : ℂ) + (v : ℂ) * Complex.I‖ ^ m
            ≤ (Kst * t ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / 4)) / (1 / 4 : ℝ) ^ m :=
              div_le_div₀ (by positivity) (hst (v := v) ht) (by positivity) hden
          _ = 4 ^ m * Kst * t ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / 4) := by
              rw [one_div (4 : ℝ), inv_pow, div_inv_eq_mul]; ring
      · rw [MeasureTheory.integral_const_mul]; dsimp [I4]; ring
    calc 1 / (2 * Real.pi) * ‖∫ v : ℝ, (f1 v - f2 v)‖
        ≤ 1 / (2 * Real.pi) * (4 ^ m * Kst * I4 * t ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ 1 / (2 * Real.pi) * (4 ^ m * Kst * (I4 + 1) * t ^ (-(1 / 2 : ℝ))) := by gcongr; linarith
      _ = 4 ^ m * Kst * (I4 + 1) / (2 * Real.pi) * t ^ (-(1 / 2 : ℝ)) := by ring
  have htri := norm_add_le ((1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, f1 v) -
      (1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, f2 v))
    ((1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, f2 v) - expTaylorCoeff (Real.log (t / (2 * Real.pi))) (m - 1))
  rw [sub_add_sub_cancel] at htri
  have hm := hmod ht
  dsimp only at hm
  change ‖(1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, f1 v) - expTaylorCoeff (Real.log (t / (2 * Real.pi))) (m - 1)‖ ≤ _
  linarith [add_mul C1 (4 ^ m * Kst * (I4 + 1) / (2 * Real.pi)) (t ^ (-(1 / 2 : ℝ)))]

theorem diagSum_asymp :
    ∃ d3 d2 d1 d0 : ℝ,
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ t : ℝ, 2 ≤ t →
            |diagSum t -
              ((1 / (2 * Real.pi ^ 2)) * (Real.log t) ^ 4 +
                d3 * (Real.log t) ^ 3 + d2 * (Real.log t) ^ 2 +
                d1 * Real.log t + d0)| ≤
              C * t ^ (-(1 / 2 : ℝ) + ε) := by
  -- Extract the real coefficients in `L = log t - log (2 * π)`
  let b0 : ℝ := (diagPsi 0).re
  let b1 : ℝ := (psi1 0).re
  let b2 : ℝ := (psi2 0).re
  let b3 : ℝ := (psi3 0).re
  let b4 : ℝ := (psi4 0).re
  let α : ℝ := Real.log (2 * Real.pi)
  have hb0 : b0 = 3 / (8 * Real.pi ^ 2) := by
    dsimp only [b0]; rw [diagPsi_zero, Complex.ofReal_re]
  -- Polynomial in `L = log t - α`:
  -- `2 * (b0 * (2/3 L^4 + 2 L^2 + 1/2) + b1 * (4/3 L^3 + 2 L) + b2 * (2 L^2 + 1) + b3 * (2 L) + b4)`
  let A4 : ℝ := (4 / 3) * b0
  let A3 : ℝ := (8 / 3) * b1
  let A2 : ℝ := 4 * b0 + 4 * b2
  let A1 : ℝ := 4 * b1 + 4 * b3
  let A0 : ℝ := b0 + 2 * b2 + 2 * b4
  have hA4 : A4 = 1 / (2 * Real.pi ^ 2) := by
    dsimp only [A4]; rw [hb0]; field_simp [Real.pi_ne_zero]; ring
  let d3 : ℝ := -4 * α * A4 + A3
  let d2 : ℝ := 6 * α ^ 2 * A4 - 3 * α * A3 + A2
  let d1 : ℝ := -4 * α ^ 3 * A4 + 3 * α ^ 2 * A3 - 2 * α * A2 + A1
  let d0 : ℝ := α ^ 4 * A4 - α ^ 3 * A3 + α ^ 2 * A2 - α * A1 + A0
  refine ⟨d3, d2, d1, d0, ?_⟩
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 8)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let σ : ℝ := -(1 / 4 : ℝ) + δ
  have hσ_gt : -(1 / 4 : ℝ) < σ := by dsimp [σ]; linarith
  have hσ_le : σ ≤ 0 := by dsimp [σ]; linarith [min_le_right (ε / 2) (1 / 8 : ℝ)]
  obtain ⟨Cp5, hCp5, hpsi5_bd⟩ := psi5_piece_bound hσ_gt hσ_le
  obtain ⟨C5, hC5, hp5⟩ := G4_pole_integral_asymp 5 (by decide) (by decide)
  obtain ⟨C4, hC4, hp4⟩ := G4_pole_integral_asymp 4 (by decide) (by decide)
  obtain ⟨C3, hC3, hp3⟩ := G4_pole_integral_asymp 3 (by decide) (by decide)
  obtain ⟨C2, hC2, hp2⟩ := G4_pole_integral_asymp 2 (by decide) (by decide)
  obtain ⟨C1, hC1, hp1⟩ := G4_pole_integral_asymp 1 (by decide) (by decide)
  let Ctot : ℝ := 2 * (Cp5 + ‖diagPsi 0‖ * C5 + ‖psi1 0‖ * C4 + ‖psi2 0‖ * C3 +
    ‖psi3 0‖ * C2 + ‖psi4 0‖ * C1)
  refine ⟨Ctot, by dsimp [Ctot]; positivity, ?_⟩
  intro t ht
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  let L : ℝ := Real.log (t / (2 * Real.pi))
  have hL_eq : L = Real.log t - α := by
    dsimp only [L, α]; exact Real.log_div ht0.ne' (by positivity)
  let J0 : ℂ := (1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) * psi5 ((1 : ℂ) + (v : ℂ) * Complex.I))
  let J5 : ℂ := (1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 5)
  let J4 : ℂ := (1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 4)
  let J3 : ℂ := (1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 3)
  let J2 : ℂ := (1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2)
  let J1 : ℂ := (1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 1)
  -- Express `diagSum t` via the 6-piece splitting of `diagKernel`
  have hdiag_split : diagSum t = 2 * (J0 + diagPsi 0 * J5 + psi1 0 * J4 +
      psi2 0 * J3 + psi3 0 * J2 + psi4 0 * J1).re := by
    rw [diagSum_eq_contour t ht]
    congr 1; congr 1
    -- Integrability of each piece on `Re w = 1`
    have hint_pole : ∀ m : ℕ, 1 ≤ m → Integrable (fun v : ℝ =>
        G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
          ((1 : ℂ) + (v : ℂ) * Complex.I) ^ m) := by
      intro m hm
      obtain ⟨Kg, _, hGbd⟩ := norm_G4_exp_strip_le (a := 1) (b := 1) (by norm_num) le_rfl
      have hw : Continuous (fun v : ℝ => (1 : ℂ) + (v : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hG : Continuous (fun v : ℝ => G4 t ((1 : ℂ) + (v : ℂ) * Complex.I)) :=
        continuous_iff_continuousAt.mpr fun v =>
          (differentiableAt_G4 t (by simp; norm_num)).continuousAt.comp hw.continuousAt
      have hne : ∀ v : ℝ, ((1 : ℂ) + (v : ℂ) * Complex.I) ^ m ≠ 0 := fun v =>
        pow_ne_zero m (fun h => by have := congrArg Complex.re h; simp at this)
      refine (integrable_exp_neg_half_sq.const_mul (Kg * t ^ 2)).mono'
        ((hG.mul (Complex.continuous_exp.comp (hw.pow 2))).div (hw.pow m) hne).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [norm_div, norm_pow]
      have hden : (1 : ℝ) ≤ ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ^ m :=
        one_le_pow₀ (by have := Complex.abs_re_le_norm ((1 : ℂ) + (v : ℂ) * Complex.I); simp at this; linarith)
      have hG' := hGbd (t := t) (x := 1) (v := v) ht ⟨le_rfl, le_rfl⟩
      simp only [Complex.ofReal_one, show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two] at hG'
      exact (div_le_self (norm_nonneg _) hden).trans hG'
    have hint_psi5 : Integrable (fun v : ℝ => G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
        psi5 ((1 : ℂ) + (v : ℂ) * Complex.I)) := by
      obtain ⟨Kg, _, hGbd⟩ := norm_G4_exp_strip_le (a := 1) (b := 1) (by norm_num) le_rfl
      obtain ⟨Cp, _, hPbd⟩ := norm_psi5_strip_le (s0 := 0) (by norm_num) (by norm_num)
      have hw : Continuous (fun v : ℝ => (1 : ℂ) + (v : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hG : Continuous (fun v : ℝ => G4 t ((1 : ℂ) + (v : ℂ) * Complex.I)) :=
        continuous_iff_continuousAt.mpr fun v =>
          (differentiableAt_G4 t (by simp; norm_num)).continuousAt.comp hw.continuousAt
      have hP : Continuous (fun v : ℝ => psi5 ((1 : ℂ) + (v : ℂ) * Complex.I)) :=
        continuous_iff_continuousAt.mpr fun v =>
          (analyticOnNhd_psi5 _ (by simp; norm_num)).continuousAt.comp hw.continuousAt
      have hI4_int : Integrable (fun v : ℝ => Real.exp (-v ^ 2 / 4)) := by
        have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
        have heq : (fun v : ℝ => Real.exp (-v ^ 2 / 4)) = fun v => Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          ext v; congr 1; ring
        rw [heq]; exact h
      have hpoly8 : ∀ v : ℝ, (1 + |v|) ^ 8 * Real.exp (-v ^ 2 / 4) ≤ (4 : ℝ) ^ 9 * 24 := by
        intro v
        have h4 : (v ^ 2 / 4) ^ 4 / 24 ≤ Real.exp (v ^ 2 / 4) := by
          have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ v ^ 2 / 4 by positivity) 5
          have hterm : (v ^ 2 / 4) ^ 4 / (Nat.factorial 4 : ℝ) ≤
              ∑ k ∈ Finset.range 5, (v ^ 2 / 4) ^ k / (Nat.factorial k : ℝ) :=
            Finset.single_le_sum (f := fun k : ℕ => (v ^ 2 / 4) ^ k / (Nat.factorial k : ℝ))
              (fun k _ => by positivity) (Finset.mem_range.mpr (by decide))
          have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
          rw [hfac] at hterm; linarith
        have h0 : (1 : ℝ) ≤ Real.exp (v ^ 2 / 4) := Real.one_le_exp (by positivity)
        have hpow8 : (1 + |v|) ^ 8 ≤ 2 ^ 8 * (1 + v ^ 8) := by
          have h1 : 1 + |v| ≤ 2 * max 1 |v| := by
            have := le_max_left (1 : ℝ) |v|; have := le_max_right (1 : ℝ) |v|; linarith
          have h2 : (1 + |v|) ^ 8 ≤ (2 * max 1 |v|) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
          rw [mul_pow] at h2
          have h3 : (max 1 |v|) ^ 8 ≤ 1 + v ^ 8 := by
            rcases le_total 1 |v| with h | h
            · rw [max_eq_right h, show |v| ^ 8 = (|v| ^ 2) ^ 4 by ring, sq_abs]; nlinarith [pow_nonneg (sq_nonneg v) 4]
            · rw [max_eq_left h, one_pow]; nlinarith [pow_nonneg (sq_nonneg v) 4]
          nlinarith
        have hinv : Real.exp (-v ^ 2 / 4) * Real.exp (v ^ 2 / 4) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have hbound_e : (1 + |v|) ^ 8 ≤ (4 : ℝ) ^ 9 * 24 * Real.exp (v ^ 2 / 4) := by
          have hv8 : v ^ 8 = 4 ^ 4 * (v ^ 2 / 4) ^ 4 := by ring
          rw [hv8] at hpow8; nlinarith [Real.exp_pos (v ^ 2 / 4)]
        have hmul := mul_le_mul_of_nonneg_right hbound_e (Real.exp_pos (-v ^ 2 / 4)).le
        calc (1 + |v|) ^ 8 * Real.exp (-v ^ 2 / 4)
            ≤ (4 : ℝ) ^ 9 * 24 * Real.exp (v ^ 2 / 4) * Real.exp (-v ^ 2 / 4) := hmul
          _ = (4 : ℝ) ^ 9 * 24 * (Real.exp (-v ^ 2 / 4) * Real.exp (v ^ 2 / 4)) := by ring
          _ = (4 : ℝ) ^ 9 * 24 := by rw [hinv, mul_one]
      refine (hI4_int.const_mul (Kg * t ^ 2 * Cp * ((4 : ℝ) ^ 9 * 24))).mono'
        ((hG.mul (Complex.continuous_exp.comp (hw.pow 2))).mul hP).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [norm_mul]
      have hG' := hGbd (t := t) (x := 1) (v := v) ht ⟨le_rfl, le_rfl⟩
      simp only [Complex.ofReal_one, show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two] at hG'
      have hP' := hPbd 1 ⟨by norm_num, le_rfl⟩ v
      simp only [Complex.ofReal_one] at hP'
      have hsplit : Real.exp (-v ^ 2 / 2) = Real.exp (-v ^ 2 / 4) * Real.exp (-v ^ 2 / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖G4 t _ * Complex.exp _‖ * ‖psi5 _‖
          ≤ (Kg * t ^ 2 * Real.exp (-v ^ 2 / 2)) * (Cp * (1 + |v|) ^ 8) :=
            mul_le_mul hG' hP' (norm_nonneg _) (by positivity)
        _ = Kg * t ^ 2 * Cp * ((1 + |v|) ^ 8 * Real.exp (-v ^ 2 / 4)) * Real.exp (-v ^ 2 / 4) := by
            rw [hsplit]; ring
        _ ≤ Kg * t ^ 2 * Cp * ((4 : ℝ) ^ 9 * 24) * Real.exp (-v ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpoly8 v) (by positivity))
              (Real.exp_pos _).le
    have hpt : ∀ v : ℝ, diagKernel t ((1 : ℂ) + (v : ℂ) * Complex.I) =
        G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
          psi5 ((1 : ℂ) + (v : ℂ) * Complex.I) +
        diagPsi 0 * (G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 5) +
        psi1 0 * (G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 4) +
        psi2 0 * (G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 3) +
        psi3 0 * (G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) +
        psi4 0 * (G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 1) := by
      intro v
      set w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I
      have hw0 : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w] at this
      dsimp only [diagKernel]
      have hr : (riemannZeta (1 + 2 * w) ^ 4 / riemannZeta (2 + 4 * w)) / w = diagPsi w / w ^ 5 :=
        (diagPsi_eq_ratio hw0).symm
      rw [mul_div_assoc, hr, diagPsi_decomp w]
      field_simp [hw0]
      ring
    simp_rw [hpt]
    let g0 : ℝ → ℂ := fun v => G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) * psi5 ((1 : ℂ) + (v : ℂ) * Complex.I)
    let gp : ℕ → ℝ → ℂ := fun m v => G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I) ^ m
    have hint_g0 : Integrable g0 := hint_psi5
    have i5 : Integrable (fun v => diagPsi 0 * gp 5 v) := (hint_pole 5 (by decide)).const_mul (diagPsi 0)
    have i4 : Integrable (fun v => psi1 0 * gp 4 v) := (hint_pole 4 (by decide)).const_mul (psi1 0)
    have i3 : Integrable (fun v => psi2 0 * gp 3 v) := (hint_pole 3 (by decide)).const_mul (psi2 0)
    have i2 : Integrable (fun v => psi3 0 * gp 2 v) := (hint_pole 2 (by decide)).const_mul (psi3 0)
    have i1 : Integrable (fun v => psi4 0 * gp 1 v) := (hint_pole 1 (by decide)).const_mul (psi4 0)
    have i05 : Integrable (fun v => g0 v + diagPsi 0 * gp 5 v) := hint_g0.add i5
    have i04 : Integrable (fun v => g0 v + diagPsi 0 * gp 5 v + psi1 0 * gp 4 v) := i05.add i4
    have i03 : Integrable (fun v => g0 v + diagPsi 0 * gp 5 v + psi1 0 * gp 4 v + psi2 0 * gp 3 v) := i04.add i3
    have i02 : Integrable (fun v => g0 v + diagPsi 0 * gp 5 v + psi1 0 * gp 4 v + psi2 0 * gp 3 v + psi3 0 * gp 2 v) := i03.add i2
    have hsplit_int : (∫ v : ℝ, g0 v + diagPsi 0 * gp 5 v + psi1 0 * gp 4 v +
        psi2 0 * gp 3 v + psi3 0 * gp 2 v + psi4 0 * gp 1 v) =
      (∫ v : ℝ, g0 v) + diagPsi 0 * (∫ v : ℝ, gp 5 v) + psi1 0 * (∫ v : ℝ, gp 4 v) +
        psi2 0 * (∫ v : ℝ, gp 3 v) + psi3 0 * (∫ v : ℝ, gp 2 v) + psi4 0 * (∫ v : ℝ, gp 1 v) := by
      rw [MeasureTheory.integral_add i02 i1, MeasureTheory.integral_add i03 i2,
        MeasureTheory.integral_add i04 i3, MeasureTheory.integral_add i05 i4,
        MeasureTheory.integral_add hint_g0 i5]
      simp_rw [MeasureTheory.integral_const_mul]
    change (1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, g0 v + diagPsi 0 * gp 5 v + psi1 0 * gp 4 v +
        psi2 0 * gp 3 v + psi3 0 * gp 2 v + psi4 0 * gp 1 v) =
      (1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, g0 v) +
        diagPsi 0 * ((1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, gp 5 v)) +
        psi1 0 * ((1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, gp 4 v)) +
        psi2 0 * ((1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, gp 3 v)) +
        psi3 0 * ((1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, gp 2 v)) +
        psi4 0 * ((1 / ((2 * Real.pi : ℝ) : ℂ)) * (∫ v : ℝ, gp 1 v))
    rw [hsplit_int]; ring
  -- Real part of the main polynomial matches `1/(2π^2) (log t)^4 + d3 (log t)^3 + ...`
  let mainC : ℂ :=
    diagPsi 0 * expTaylorCoeff L 4 + psi1 0 * expTaylorCoeff L 3 +
    psi2 0 * expTaylorCoeff L 2 + psi3 0 * expTaylorCoeff L 1 + psi4 0 * expTaylorCoeff L 0
  have hmain_re : 2 * mainC.re =
      (1 / (2 * Real.pi ^ 2)) * (Real.log t) ^ 4 +
      d3 * (Real.log t) ^ 3 + d2 * (Real.log t) ^ 2 + d1 * Real.log t + d0 := by
    have hre_c : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r => by simp
    have hmeq : mainC =
        diagPsi 0 * (((2 / 3 : ℝ) * L ^ 4 + 2 * L ^ 2 + 1 / 2 : ℝ) : ℂ) +
        psi1 0 * (((4 / 3 : ℝ) * L ^ 3 + 2 * L : ℝ) : ℂ) +
        psi2 0 * ((2 * L ^ 2 + 1 : ℝ) : ℂ) +
        psi3 0 * ((2 * L : ℝ) : ℂ) +
        psi4 0 * ((1 : ℝ) : ℂ) := by
      dsimp only [mainC, expTaylorCoeff]; push_cast; ring
    rw [hmeq]
    simp only [Complex.add_re, hre_c]
    change 2 * (b0 * ((2 / 3) * L ^ 4 + 2 * L ^ 2 + 1 / 2) +
        b1 * ((4 / 3) * L ^ 3 + 2 * L) + b2 * (2 * L ^ 2 + 1) + b3 * (2 * L) + b4 * 1) = _
    rw [← hA4, hL_eq]
    dsimp only [d3, d2, d1, d0, A4, A3, A2, A1, A0]
    ring
  -- Final triangle inequality
  let Z : ℂ := J0 + diagPsi 0 * (J5 - expTaylorCoeff L 4) +
      psi1 0 * (J4 - expTaylorCoeff L 3) + psi2 0 * (J3 - expTaylorCoeff L 2) +
      psi3 0 * (J2 - expTaylorCoeff L 1) + psi4 0 * (J1 - expTaylorCoeff L 0)
  have hsub_eq : diagSum t - ((1 / (2 * Real.pi ^ 2)) * (Real.log t) ^ 4 +
      d3 * (Real.log t) ^ 3 + d2 * (Real.log t) ^ 2 + d1 * Real.log t + d0) = 2 * Z.re := by
    rw [hdiag_split, ← hmain_re, ← mul_sub, ← Complex.sub_re]
    refine congrArg (fun u : ℂ => 2 * u.re) ?_
    change (J0 + diagPsi 0 * J5 + psi1 0 * J4 + psi2 0 * J3 + psi3 0 * J2 + psi4 0 * J1) -
      (diagPsi 0 * expTaylorCoeff L 4 + psi1 0 * expTaylorCoeff L 3 +
        psi2 0 * expTaylorCoeff L 2 + psi3 0 * expTaylorCoeff L 1 + psi4 0 * expTaylorCoeff L 0) =
      J0 + diagPsi 0 * (J5 - expTaylorCoeff L 4) + psi1 0 * (J4 - expTaylorCoeff L 3) +
        psi2 0 * (J3 - expTaylorCoeff L 2) + psi3 0 * (J2 - expTaylorCoeff L 1) +
        psi4 0 * (J1 - expTaylorCoeff L 0)
    generalize J0 = a0; generalize J5 = a5; generalize J4 = a4
    generalize J3 = a3; generalize J2 = a2; generalize J1 = a1
    ring
  rw [hsub_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hre_le : |Z.re| ≤ ‖Z‖ := Complex.abs_re_le_norm Z
  have hpow_le1 : t ^ (2 * σ) ≤ t ^ (-(1 / 2 : ℝ) + ε) := by
    refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
    have : δ ≤ ε / 2 := min_le_left _ _
    dsimp [σ]; linarith
  have hpow_le2 : t ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hb_p5 : ‖J0‖ ≤ Cp5 * t ^ (-(1 / 2 : ℝ) + ε) :=
    (hpsi5_bd ht).trans (mul_le_mul_of_nonneg_left hpow_le1 hCp5.le)
  have hb_5 : ‖J5 - expTaylorCoeff L 4‖ ≤ C5 * t ^ (-(1 / 2 : ℝ) + ε) :=
    (hp5 ht).trans (mul_le_mul_of_nonneg_left hpow_le2 hC5.le)
  have hb_4 : ‖J4 - expTaylorCoeff L 3‖ ≤ C4 * t ^ (-(1 / 2 : ℝ) + ε) :=
    (hp4 ht).trans (mul_le_mul_of_nonneg_left hpow_le2 hC4.le)
  have hb_3 : ‖J3 - expTaylorCoeff L 2‖ ≤ C3 * t ^ (-(1 / 2 : ℝ) + ε) :=
    (hp3 ht).trans (mul_le_mul_of_nonneg_left hpow_le2 hC3.le)
  have hb_2 : ‖J2 - expTaylorCoeff L 1‖ ≤ C2 * t ^ (-(1 / 2 : ℝ) + ε) :=
    (hp2 ht).trans (mul_le_mul_of_nonneg_left hpow_le2 hC2.le)
  have hb_1 : ‖J1 - expTaylorCoeff L 0‖ ≤ C1 * t ^ (-(1 / 2 : ℝ) + ε) :=
    (hp1 ht).trans (mul_le_mul_of_nonneg_left hpow_le2 hC1.le)
  have hZ_norm : ‖Z‖ ≤ (Cp5 + ‖diagPsi 0‖ * C5 + ‖psi1 0‖ * C4 + ‖psi2 0‖ * C3 +
      ‖psi3 0‖ * C2 + ‖psi4 0‖ * C1) * t ^ (-(1 / 2 : ℝ) + ε) := by
    have t1 := norm_add_le (J0 + diagPsi 0 * (J5 - expTaylorCoeff L 4) +
        psi1 0 * (J4 - expTaylorCoeff L 3) + psi2 0 * (J3 - expTaylorCoeff L 2) +
        psi3 0 * (J2 - expTaylorCoeff L 1)) (psi4 0 * (J1 - expTaylorCoeff L 0))
    have t2 := norm_add_le (J0 + diagPsi 0 * (J5 - expTaylorCoeff L 4) +
        psi1 0 * (J4 - expTaylorCoeff L 3) + psi2 0 * (J3 - expTaylorCoeff L 2))
        (psi3 0 * (J2 - expTaylorCoeff L 1))
    have t3 := norm_add_le (J0 + diagPsi 0 * (J5 - expTaylorCoeff L 4) +
        psi1 0 * (J4 - expTaylorCoeff L 3)) (psi2 0 * (J3 - expTaylorCoeff L 2))
    have t4 := norm_add_le (J0 + diagPsi 0 * (J5 - expTaylorCoeff L 4))
        (psi1 0 * (J4 - expTaylorCoeff L 3))
    have t5 := norm_add_le J0 (diagPsi 0 * (J5 - expTaylorCoeff L 4))
    simp only [norm_mul] at t1 t2 t3 t4 t5
    have m5 := mul_le_mul_of_nonneg_left hb_5 (norm_nonneg (diagPsi 0))
    have m4 := mul_le_mul_of_nonneg_left hb_4 (norm_nonneg (psi1 0))
    have m3 := mul_le_mul_of_nonneg_left hb_3 (norm_nonneg (psi2 0))
    have m2 := mul_le_mul_of_nonneg_left hb_2 (norm_nonneg (psi3 0))
    have m1 := mul_le_mul_of_nonneg_left hb_1 (norm_nonneg (psi4 0))
    change ‖J0 + diagPsi 0 * (J5 - expTaylorCoeff L 4) + psi1 0 * (J4 - expTaylorCoeff L 3) +
        psi2 0 * (J3 - expTaylorCoeff L 2) + psi3 0 * (J2 - expTaylorCoeff L 1) +
        psi4 0 * (J1 - expTaylorCoeff L 0)‖ ≤ _
    linarith only [t1, t2, t3, t4, t5, hb_p5, m5, m4, m3, m2, m1]
  calc 2 * |Z.re| ≤ 2 * ‖Z‖ := by linarith only [hre_le]
    _ ≤ Ctot * t ^ (-(1 / 2 : ℝ) + ε) := by dsimp only [Ctot]; linarith only [hZ_norm]

end

end HeathBrown1979

