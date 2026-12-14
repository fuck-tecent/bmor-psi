import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorputA
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorputB
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorputSmooth

open Finset BigOperators MeasureTheory
open scoped FourierTransform

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Fresnel integral `Ω(ω) = ∫_0^ω e(λ^2) dλ` and Fresnel IBP -/

private def fresnelOmega (ω : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..ω, eC (s ^ 2)

private lemma hasDerivAt_fresnelOmega (ω : ℝ) :
    HasDerivAt fresnelOmega (eC (ω ^ 2)) ω := by
  have hcont : Continuous (fun s : ℝ => eC (s ^ 2)) := continuous_eC.comp (continuous_pow 2)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 ω)
    (hcont.stronglyMeasurableAtFilter volume (nhds ω)) hcont.continuousAt

private lemma continuous_fresnelOmega : Continuous fresnelOmega :=
  continuous_iff_continuousAt.mpr fun ω => (hasDerivAt_fresnelOmega ω).continuousAt

private lemma fresnelOmega_neg (ω : ℝ) : fresnelOmega (-ω) = -fresnelOmega ω := by
  unfold fresnelOmega
  have h1 : (∫ s in (0 : ℝ)..(-ω), eC (s ^ 2)) = ∫ s in (0 : ℝ)..(-ω), eC ((-s) ^ 2) :=
    intervalIntegral.integral_congr fun s _ => by rw [neg_sq]
  rw [h1, intervalIntegral.integral_comp_neg (fun s => eC (s ^ 2)), neg_zero, neg_neg,
    intervalIntegral.integral_symm]

private lemma norm_fresnelOmega_le (ω : ℝ) : ‖fresnelOmega ω‖ ≤ 2 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → ‖fresnelOmega x‖ ≤ 2 := by
    intro x hx
    by_cases hx1 : x ≤ 1
    · unfold fresnelOmega
      have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) x, ‖eC (s ^ 2)‖ ≤ 1 := fun s _ => (norm_eC _).le
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero, abs_of_nonneg hx, one_mul] at hle
      linarith
    · push Not at hx1
      have hcont : Continuous (fun s : ℝ => eC (s ^ 2)) := continuous_eC.comp (continuous_pow 2)
      have hsplit : fresnelOmega x =
          (∫ s in (0 : ℝ)..(1 : ℝ), eC (s ^ 2)) + ∫ s in (1 : ℝ)..x, eC (s ^ 2) := by
        unfold fresnelOmega
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 x)).symm
      rw [hsplit]
      have hpart1 : ‖∫ s in (0 : ℝ)..(1 : ℝ), eC (s ^ 2)‖ ≤ 1 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s : ℝ => eC (s ^ 2)) (a := 0) (b := 1) (C := 1) fun s _ => (norm_eC _).le
        simpa using hle
      have hpart2 : ‖∫ s in (1 : ℝ)..x, eC (s ^ 2)‖ ≤ 1 := by
        let c : ℂ := 4 * Real.pi * Complex.I
        have hc_ne : c ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
        have hcnorm : ‖c‖ = 4 * Real.pi := by
          dsimp only [c]
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
        let u : ℝ → ℂ := fun s => (c * (s : ℂ))⁻¹
        let u' : ℝ → ℂ := fun s => -(c * (s : ℂ) ^ 2)⁻¹
        let v : ℝ → ℂ := fun s => eC (s ^ 2)
        let v' : ℝ → ℂ := fun s => c * (s : ℂ) * eC (s ^ 2)
        have hu : ∀ s ∈ Set.uIcc (1 : ℝ) x, HasDerivAt u (u' s) s := by
          intro s hs
          rw [Set.uIcc_of_le hx1.le] at hs
          have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
          have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
          have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
          have h2 := h1.inv (mul_ne_zero hc_ne hsC)
          convert h2 using 1
          dsimp only [u']; field_simp [hc_ne, hsC]
        have hv : ∀ s ∈ Set.uIcc (1 : ℝ) x, HasDerivAt v (v' s) s := by
          intro s _
          have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
          convert hasDerivAt_eC_comp hsq using 1
          dsimp only [v', c]; push_cast; ring
        have hu'_int : IntervalIntegrable u' volume 1 x := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hx1.le]
          refine ContinuousOn.neg (ContinuousOn.inv₀ ?_ fun s hs => ?_)
          · exact continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).pow 2)
          · exact mul_ne_zero hc_ne (pow_ne_zero 2 (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hs.1).ne'))
        have hv'_int : IntervalIntegrable v' volume 1 x :=
          ((continuous_const.mul Complex.continuous_ofReal).mul hcont).intervalIntegrable 1 x
        have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
        have hcongr : ∫ s in (1 : ℝ)..x, eC (s ^ 2) = ∫ s in (1 : ℝ)..x, u s * v' s := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le hx1.le] at hs
          have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hs.1).ne'
          dsimp only [u, v']; field_simp [hc_ne, hsC]
        rw [hcongr, hibp]
        have hux : ‖u x * v x‖ ≤ 1 / (4 * Real.pi) := by
          rw [norm_mul, norm_eC, mul_one]
          dsimp only [u]
          rw [norm_inv, norm_mul, hcnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
            one_div]
          exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
        have hu1 : ‖u 1 * v 1‖ ≤ 1 / (4 * Real.pi) := by
          rw [norm_mul, norm_eC, mul_one]
          dsimp only [u]
          rw [Complex.ofReal_one, mul_one, norm_inv, hcnorm, one_div]
        have hint : ‖∫ s in (1 : ℝ)..x, u' s * v s‖ ≤ 1 / (4 * Real.pi) := by
          have hnorm_le : ‖∫ s in (1 : ℝ)..x, u' s * v s‖ ≤ ∫ s in (1 : ℝ)..x, ‖u' s * v s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx1.le
          have hpt : ∀ s ∈ Set.uIcc (1 : ℝ) x, ‖u' s * v s‖ = (1 / (4 * Real.pi)) * (s ^ 2)⁻¹ := by
            intro s hs
            rw [Set.uIcc_of_le hx1.le] at hs
            have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
            rw [norm_mul, norm_eC, mul_one]
            dsimp only [u']
            rw [norm_neg, norm_inv, norm_mul, hcnorm, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hspos, one_div, mul_inv]
          have hcongr2 : ∫ s in (1 : ℝ)..x, ‖u' s * v s‖ =
              (1 / (4 * Real.pi)) * ∫ s in (1 : ℝ)..x, (s ^ 2)⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr hpt
          have hint_inv : ∫ s in (1 : ℝ)..x, (s ^ 2)⁻¹ = 1 - x⁻¹ := by
            have hderiv : ∀ s ∈ Set.uIcc (1 : ℝ) x, HasDerivAt (fun y : ℝ => -y⁻¹) ((s ^ 2)⁻¹) s := by
              intro s hs; rw [Set.uIcc_of_le hx1.le] at hs
              have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
              convert (hasDerivAt_inv hspos.ne').const_mul (-1) using 1
              · ext y; ring
              · ring
            have hint_c : IntervalIntegrable (fun s : ℝ => (s ^ 2)⁻¹) volume 1 x := by
              refine ContinuousOn.intervalIntegrable ?_
              rw [Set.uIcc_of_le hx1.le]
              exact (continuousOn_pow 2).inv₀ fun s hs => pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hs.1).ne'
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c]
            simp; ring
          rw [hcongr2, hint_inv] at hnorm_le
          have h1mx : 1 - x⁻¹ ≤ 1 := by have : 0 < x⁻¹ := inv_pos.mpr (by linarith); linarith
          calc ‖∫ s in (1 : ℝ)..x, u' s * v s‖
              ≤ (1 / (4 * Real.pi)) * (1 - x⁻¹) := hnorm_le
            _ ≤ (1 / (4 * Real.pi)) * 1 := mul_le_mul_of_nonneg_left h1mx (by positivity)
            _ = 1 / (4 * Real.pi) := mul_one _
        have htri : ‖u x * v x - u 1 * v 1 - ∫ s in (1 : ℝ)..x, u' s * v s‖ ≤
            ‖u x * v x‖ + ‖u 1 * v 1‖ + ‖∫ s in (1 : ℝ)..x, u' s * v s‖ := by
          have h1 := norm_sub_le (u x * v x - u 1 * v 1) (∫ s in (1 : ℝ)..x, u' s * v s)
          have h2 := norm_sub_le (u x * v x) (u 1 * v 1)
          linarith only [h1, h2]
        have h3pi : 3 / (4 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
        have h3sum : 1 / (4 * Real.pi) + 1 / (4 * Real.pi) + 1 / (4 * Real.pi) = 3 / (4 * Real.pi) := by ring
        linarith
      exact (norm_add_le _ _).trans (by linarith)
  by_cases h0 : 0 ≤ ω
  · exact hnonneg ω h0
  · push Not at h0
    have hneg : ‖fresnelOmega ω‖ = ‖fresnelOmega (-ω)‖ := by
      have := fresnelOmega_neg (-ω); rw [neg_neg] at this; rw [this, norm_neg]
    rw [hneg]
    exact hnonneg (-ω) (by linarith)

private lemma ibp_fresnel_step {A B : ℝ} (hAB : A ≤ B) (H H' ω ω' : ℝ → ℝ)
    (hH : ∀ m ∈ Set.Icc A B, HasDerivAt H (H' m) m)
    (hω : ∀ m ∈ Set.Icc A B, HasDerivAt ω (ω' m) m)
    (hH'_cont : ContinuousOn H' (Set.Icc A B))
    (hω'_cont : ContinuousOn ω' (Set.Icc A B))
    (hHA : H A = 0) (hHB : H B = 0) :
    ∫ m in A..B, ((H m * ω' m : ℝ) : ℂ) * eC (ω m ^ 2) =
      -∫ m in A..B, (H' m : ℂ) * fresnelOmega (ω m) := by
  let U : ℝ → ℂ := fun m => (H m : ℂ)
  let U' : ℝ → ℂ := fun m => (H' m : ℂ)
  let V : ℝ → ℂ := fun m => fresnelOmega (ω m)
  let V' : ℝ → ℂ := fun m => (ω' m : ℂ) * eC (ω m ^ 2)
  have hU : ∀ m ∈ Set.uIcc A B, HasDerivAt U (U' m) m := by
    intro m hm; rw [Set.uIcc_of_le hAB] at hm; exact (hH m hm).ofReal_comp
  have hV : ∀ m ∈ Set.uIcc A B, HasDerivAt V (V' m) m := by
    intro m hm; rw [Set.uIcc_of_le hAB] at hm
    have hc := (hasDerivAt_fresnelOmega (ω m)).scomp m (hω m hm)
    simpa [V, V', Function.comp_def, Complex.real_smul] using hc
  have hω_cont : ContinuousOn ω (Set.Icc A B) := fun m hm => (hω m hm).continuousAt.continuousWithinAt
  have hU'_int : IntervalIntegrable U' volume A B := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hAB]; exact Complex.continuous_ofReal.comp_continuousOn hH'_cont
  have hV'_int : IntervalIntegrable V' volume A B := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hAB]
    exact (Complex.continuous_ofReal.comp_continuousOn hω'_cont).mul
      (continuous_eC.comp_continuousOn (hω_cont.pow 2))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'_int hV'_int
  have hUA : U A = 0 := by simp [U, hHA]
  have hUB : U B = 0 := by simp [U, hHB]
  rw [hUA, hUB, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hcongr : ∫ m in A..B, ((H m * ω' m : ℝ) : ℂ) * eC (ω m ^ 2) = ∫ m in A..B, U m * V' m := by
    refine intervalIntegral.integral_congr fun m _ => ?_
    dsimp only [U, V']; push_cast; ring
  rw [hcongr, hibp]

/-! ### 2. Stationary-phase change of phase `ω(t, m) = √(t / m) - √(l * m)` -/

private def omPhase (l t m : ℝ) : ℝ := Real.sqrt (t / m) - Real.sqrt (l * m)
private def omM (l t m : ℝ) : ℝ :=
  -(1 / 2) * (t ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2) + l ^ ((1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2))
private def omMM (l t m : ℝ) : ℝ :=
  (1 / 4) * (3 * t ^ ((1 : ℝ) / 2) * m ^ (-(5 : ℝ) / 2) + l ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2))
private def omMMM (l t m : ℝ) : ℝ :=
  -(1 / 8) * (15 * t ^ ((1 : ℝ) / 2) * m ^ (-(7 : ℝ) / 2) + 3 * l ^ ((1 : ℝ) / 2) * m ^ (-(5 : ℝ) / 2))
private def omT (t m : ℝ) : ℝ := (1 / 2) * t ^ (-(1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2)
private def omTM (t m : ℝ) : ℝ := -(1 / 4) * t ^ (-(1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2)
private def omTMM (t m : ℝ) : ℝ := (3 / 8) * t ^ (-(1 : ℝ) / 2) * m ^ (-(5 : ℝ) / 2)

private lemma omPhase_derivs_m {l t m : ℝ} (hl : 0 < l) (ht : 0 < t) (hm : 0 < m) :
    HasDerivAt (fun x => omPhase l t x) (omM l t m) m ∧
    HasDerivAt (fun x => omM l t x) (omMM l t m) m ∧
    HasDerivAt (fun x => omMM l t x) (omMMM l t m) m ∧
    HasDerivAt (fun x => omT t x) (omTM t m) m := by
  have heq : ∀ᶠ x in nhds m, omPhase l t x =
      t ^ ((1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2) - l ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) := by
    filter_upwards [eventually_gt_nhds hm] with x hx
    unfold omPhase
    rw [Real.sqrt_div ht.le, Real.sqrt_mul hl.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hx.le, neg_div]
  have hd1 : HasDerivAt (fun x => omPhase l t x) (omM l t m) m := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have ha := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hm.ne')).const_mul (t ^ ((1 : ℝ) / 2))
    have hb := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hm.ne')).const_mul (l ^ ((1 : ℝ) / 2))
    convert ha.sub hb using 1; unfold omM; norm_num; ring
  have hd2 : HasDerivAt (fun x => omM l t x) (omMM l t m) m := by
    have ha := (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl hm.ne')).const_mul (t ^ ((1 : ℝ) / 2))
    have hb := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hm.ne')).const_mul (l ^ ((1 : ℝ) / 2))
    convert (ha.add hb).const_mul (-(1 / 2)) using 1
    · ext x; unfold omM; simp only [Pi.add_apply]
    · unfold omMM; norm_num; ring
  have hd3 : HasDerivAt (fun x => omMM l t x) (omMMM l t m) m := by
    have ha := (Real.hasDerivAt_rpow_const (p := -(5 : ℝ) / 2) (Or.inl hm.ne')).const_mul (3 * t ^ ((1 : ℝ) / 2))
    have hb := (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl hm.ne')).const_mul (l ^ ((1 : ℝ) / 2))
    convert (ha.add hb).const_mul (1 / 4) using 1
    · ext x; unfold omMM; simp only [Pi.add_apply]
    · unfold omMMM; norm_num; ring
  have hd4 : HasDerivAt (fun x => omT t x) (omTM t m) m := by
    have ha := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hm.ne')).const_mul
      ((1 / 2) * t ^ (-(1 : ℝ) / 2))
    convert ha using 1
    · ext x; unfold omT; ring
    · unfold omTM; norm_num; ring
  exact ⟨hd1, hd2, hd3, hd4⟩

private lemma omPhase_derivs_t {l t m : ℝ} (_hl : 0 < l) (ht : 0 < t) (hm : 0 < m) :
    HasDerivAt (fun s => omPhase l s m) (omT t m) t ∧
    HasDerivAt (fun s => omM l s m) (omTM t m) t ∧
    HasDerivAt (fun s => omMM l s m) (omTMM t m) t := by
  have heq : ∀ᶠ s in nhds t, omPhase l s m =
      m ^ (-(1 : ℝ) / 2) * s ^ ((1 : ℝ) / 2) - Real.sqrt (l * m) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    unfold omPhase
    rw [Real.sqrt_div hs.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, div_eq_mul_inv,
      ← Real.rpow_neg hm.le, neg_div, mul_comm]
  have hd1 : HasDerivAt (fun s => omPhase l s m) (omT t m) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have ha := ((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl ht.ne')).const_mul
      (m ^ (-(1 : ℝ) / 2))).sub (hasDerivAt_const t (Real.sqrt (l * m)))
    convert ha using 1; unfold omT; norm_num; ring
  have hd2 : HasDerivAt (fun s => omM l s m) (omTM t m) t := by
    have ha := ((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl ht.ne')).mul_const
      (m ^ (-(3 : ℝ) / 2))).add (hasDerivAt_const t (l ^ ((1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2)))
    convert ha.const_mul (-(1 / 2)) using 1
    · ext s; unfold omM; simp only [Pi.add_apply]
    · unfold omTM; norm_num; ring
  have hd3 : HasDerivAt (fun s => omMM l s m) (omTMM t m) t := by
    have ha := (((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl ht.ne')).const_mul 3).mul_const
      (m ^ (-(5 : ℝ) / 2))).add (hasDerivAt_const t (l ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2)))
    convert ha.const_mul (1 / 4) using 1
    · ext s; unfold omMM; simp only [Pi.add_apply]
    · unfold omTMM; norm_num; ring
  exact ⟨hd1, hd2, hd3⟩

private lemma omM_neg {l t m : ℝ} (hl : 0 < l) (ht : 0 < t) (hm : 0 < m) :
    omM l t m < 0 := by
  unfold omM
  have h1 : 0 < t ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2) := by positivity
  have h2 : 0 < l ^ ((1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2) := by positivity
  linarith

private lemma om_ratio_bounds {M T t l m : ℝ} (hM : 0 < M) (hT : 0 < T) (hl : 0 < l)
    (ht1 : T ≤ t) (hm1 : (4 / 5) * M ≤ m) (hm2 : m ≤ (11 / 5) * M) :
    let W := |omM l t m|
    0 < W ∧
    1 / W ≤ 8 * Real.sqrt (M ^ 3 / T) ∧
    |omMM l t m| / W ≤ 2 / M ∧
    |omMMM l t m| / W ≤ 6 / M ^ 2 ∧
    |omT t m| / W ≤ 3 * M / T ∧
    |omTM t m| / W ≤ 1 / (2 * T) ∧
    |omTMM t m| / W ≤ 1 / (T * M) := by
  intro W
  have hmpos : 0 < m := by linarith
  have htpos : 0 < t := lt_of_lt_of_le hT ht1
  have hW_eq : W = (1 / 2) * (t ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2) + l ^ ((1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2)) := by
    dsimp only [W]; rw [abs_of_neg (omM_neg hl htpos hmpos)]; unfold omM; ring
  have hA : 0 < t ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2) := by positivity
  have hB : 0 < l ^ ((1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2) := by positivity
  have hW_pos : 0 < W := by linarith
  have hW_ge_A : (1 / 2) * (t ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2)) ≤ W := by linarith
  have hm_rpow1 : m ^ (-(5 : ℝ) / 2) = m⁻¹ * m ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hmpos]; norm_num
  have hm_rpow2 : m ^ (-(3 : ℝ) / 2) = m⁻¹ * m ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hmpos]; norm_num
  have hm_rpow3 : m ^ (-(7 : ℝ) / 2) = (m ^ 2)⁻¹ * m ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast m 2, ← Real.rpow_neg hmpos.le, ← Real.rpow_add hmpos]; norm_num
  have hm_rpow4 : m ^ (-(5 : ℝ) / 2) = (m ^ 2)⁻¹ * m ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast m 2, ← Real.rpow_neg hmpos.le, ← Real.rpow_add hmpos]; norm_num
  have ht_rpow : t ^ (-(1 : ℝ) / 2) = t⁻¹ * t ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add htpos]; norm_num
  have hm_rpow5 : m ^ (-(1 : ℝ) / 2) = m * m ^ (-(3 : ℝ) / 2) := by
    conv_rhs => lhs; rw [← Real.rpow_one m]
    rw [← Real.rpow_add hmpos]; norm_num
  refine ⟨hW_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hW_lo : (1 / 8) * Real.sqrt (T / M ^ 3) ≤ W := by
      have ht_lo : T ^ ((1 : ℝ) / 2) ≤ t ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hT.le ht1 (by norm_num)
      have hm_lo : ((11 / 5) * M) ^ (-(3 : ℝ) / 2) ≤ m ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hmpos hm2 (by norm_num)
      have h115 : (1 / 4 : ℝ) ≤ (11 / 5 : ℝ) ^ (-(3 : ℝ) / 2) := by
        have h1 : (11 / 5 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
          have hsq : ((11 / 5 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (11 / 5 : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]; norm_num
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 11 / 5) ((3 : ℝ) / 2)]
        rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), one_div]
        exact inv_anti₀ (by positivity) h1
      have hsq_eq : Real.sqrt (T / M ^ 3) = T ^ ((1 : ℝ) / 2) * M ^ (-(3 : ℝ) / 2) := by
        rw [Real.sqrt_div hT.le, Real.sqrt_eq_rpow T, Real.sqrt_eq_rpow (M ^ 3),
          ← Real.rpow_natCast M 3, ← Real.rpow_mul hM.le,
          show ((3 : ℕ) : ℝ) * (1 / 2) = (3 : ℝ) / 2 by norm_num, div_eq_mul_inv,
          ← Real.rpow_neg hM.le, neg_div]
      rw [hsq_eq]
      calc (1 / 8) * (T ^ ((1 : ℝ) / 2) * M ^ (-(3 : ℝ) / 2))
          = (1 / 2) * (T ^ ((1 : ℝ) / 2) * ((1 / 4) * M ^ (-(3 : ℝ) / 2))) := by ring
        _ ≤ (1 / 2) * (T ^ ((1 : ℝ) / 2) * ((11 / 5 : ℝ) ^ (-(3 : ℝ) / 2) * M ^ (-(3 : ℝ) / 2))) := by
            gcongr
        _ = (1 / 2) * (T ^ ((1 : ℝ) / 2) * ((11 / 5) * M) ^ (-(3 : ℝ) / 2)) := by
            rw [Real.mul_rpow (by norm_num) hM.le]
        _ ≤ (1 / 2) * (t ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2)) := by gcongr
        _ ≤ W := hW_ge_A
    have hinv_sq : 1 / ((1 / 8) * Real.sqrt (T / M ^ 3)) = 8 * Real.sqrt (M ^ 3 / T) := by
      rw [one_div, mul_inv, ← Real.sqrt_inv, inv_div]; norm_num
    rw [← hinv_sq]
    exact one_div_le_one_div_of_le (by positivity) hW_lo
  · rw [div_le_iff₀ hW_pos]
    unfold omMM
    rw [abs_of_pos (by positivity), hm_rpow2, hm_rpow1]
    have h1 : (1 / 4) * (3 * t ^ ((1 : ℝ) / 2) * (m⁻¹ * m ^ (-(3 : ℝ) / 2)) +
        l ^ ((1 : ℝ) / 2) * (m⁻¹ * m ^ (-(1 : ℝ) / 2))) ≤ (3 / (2 * m)) * W := by
      rw [hW_eq]
      have : 0 ≤ m⁻¹ * (l ^ ((1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2)) := by positivity
      rw [show (3 / (2 * m)) * ((1 / 2) * (t ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2) +
        l ^ ((1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2))) =
        (3 / 4) * (t ^ ((1 : ℝ) / 2) * (m⁻¹ * m ^ (-(3 : ℝ) / 2))) +
        (3 / 4) * (m⁻¹ * (l ^ ((1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2))) by ring]
      linarith
    have h2 : 3 / (2 * m) ≤ 2 / M := by
      rw [div_le_div_iff₀ (by positivity) hM]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hW_pos.le)
  · rw [div_le_iff₀ hW_pos]
    unfold omMMM
    rw [show -(1 / 8) * (15 * t ^ ((1 : ℝ) / 2) * m ^ (-(7 : ℝ) / 2) +
      3 * l ^ ((1 : ℝ) / 2) * m ^ (-(5 : ℝ) / 2)) =
      -((1 / 8) * (15 * t ^ ((1 : ℝ) / 2) * m ^ (-(7 : ℝ) / 2) +
      3 * l ^ ((1 : ℝ) / 2) * m ^ (-(5 : ℝ) / 2))) by ring, abs_neg,
      abs_of_pos (by positivity), hm_rpow3, hm_rpow4]
    have h1 : (1 / 8) * (15 * t ^ ((1 : ℝ) / 2) * ((m ^ 2)⁻¹ * m ^ (-(3 : ℝ) / 2)) +
        3 * l ^ ((1 : ℝ) / 2) * ((m ^ 2)⁻¹ * m ^ (-(1 : ℝ) / 2))) ≤ (15 / (4 * m ^ 2)) * W := by
      rw [hW_eq]
      have : 0 ≤ (m ^ 2)⁻¹ * (l ^ ((1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2)) := by positivity
      rw [show (15 / (4 * m ^ 2)) * ((1 / 2) * (t ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2) +
        l ^ ((1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2))) =
        (15 / 8) * (t ^ ((1 : ℝ) / 2) * ((m ^ 2)⁻¹ * m ^ (-(3 : ℝ) / 2))) +
        (15 / 8) * ((m ^ 2)⁻¹ * (l ^ ((1 : ℝ) / 2) * m ^ (-(1 : ℝ) / 2))) by ring]
      linarith
    have h2 : 15 / (4 * m ^ 2) ≤ 6 / M ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hW_pos.le)
  · rw [div_le_iff₀ hW_pos]
    unfold omT
    rw [abs_of_pos (by positivity), ht_rpow, hm_rpow5]
    have h1 : (1 / 2) * (t⁻¹ * t ^ ((1 : ℝ) / 2)) * (m * m ^ (-(3 : ℝ) / 2)) =
        (m / t) * ((1 / 2) * (t ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2))) := by ring
    have h2 : m / t ≤ 3 * M / T := by
      rw [div_le_div_iff₀ htpos hT]; nlinarith
    rw [h1]
    exact (mul_le_mul_of_nonneg_left hW_ge_A (by positivity)).trans
      (mul_le_mul_of_nonneg_right h2 hW_pos.le)
  · rw [div_le_iff₀ hW_pos]
    unfold omTM
    rw [show -(1 / 4) * t ^ (-(1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2) =
      -((1 / 4) * t ^ (-(1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2)) by ring, abs_neg,
      abs_of_pos (by positivity), ht_rpow]
    have h1 : (1 / 4) * (t⁻¹ * t ^ ((1 : ℝ) / 2)) * m ^ (-(3 : ℝ) / 2) =
        (1 / (2 * t)) * ((1 / 2) * (t ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2))) := by ring
    have h2 : 1 / (2 * t) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [h1]
    exact (mul_le_mul_of_nonneg_left hW_ge_A (by positivity)).trans
      (mul_le_mul_of_nonneg_right h2 hW_pos.le)
  · rw [div_le_iff₀ hW_pos]
    unfold omTMM
    rw [abs_of_pos (by positivity), ht_rpow, hm_rpow1]
    have h1 : (3 / 8) * (t⁻¹ * t ^ ((1 : ℝ) / 2)) * (m⁻¹ * m ^ (-(3 : ℝ) / 2)) =
        (3 / (4 * t * m)) * ((1 / 2) * (t ^ ((1 : ℝ) / 2) * m ^ (-(3 : ℝ) / 2))) := by ring
    have h2 : 3 / (4 * t * m) ≤ 1 / (T * M) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    rw [h1]
    exact (mul_le_mul_of_nonneg_left hW_ge_A (by positivity)).trans
      (mul_le_mul_of_nonneg_right h2 hW_pos.le)

/-! ### 3. Stationary-phase coefficient `b1Fun`, bound, and `t`-Lipschitz regularity -/

private def b1Fun (r : ℕ) (M l t : ℝ) : ℂ :=
  ∫ m in ((4 / 5) * M)..((11 / 5) * M), (phiWeight r M m : ℂ) * eC (omPhase l t m ^ 2)

private def gStat (r : ℕ) (M l t m : ℝ) : ℝ :=
  (deriv (phiWeight r M) m * omM l t m - phiWeight r M m * omMM l t m) / (omM l t m) ^ 2

private def gStatT (r : ℕ) (M l t m : ℝ) : ℝ :=
  (-deriv (phiWeight r M) m * omTM t m - phiWeight r M m * omTMM t m) / (omM l t m) ^ 2 +
    2 * phiWeight r M m * omMM l t m * omTM t m / (omM l t m) ^ 3

private lemma b1Fun_eq_fresnel_ibp {r : ℕ} (hr : 4 ≤ r) {M l t : ℝ} (hM : 0 < M) (hl : 0 < l)
    (ht : 0 < t) :
    b1Fun r M l t = -∫ m in ((4 / 5) * M)..((11 / 5) * M),
      (gStat r M l t m : ℂ) * fresnelOmega (omPhase l t m) := by
  set A : ℝ := (4 / 5) * M
  set B : ℝ := (11 / 5) * M
  have hAB : A ≤ B := by dsimp only [A, B]; linarith
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hsm := phiWeight_smooth_derivs (by omega : 1 ≤ r) hM
  have hcd2 : ContDiff ℝ (2 : ℕ) (phiWeight r M) := hsm.1.of_le (by exact_mod_cast (show 2 ≤ r - 1 by omega))
  have hφ_hd : ∀ m, HasDerivAt (phiWeight r M) (deriv (phiWeight r M) m) m := fun m =>
    (hcd2.differentiable (by norm_num) m).hasDerivAt
  have hφ1_cont : Continuous (deriv (phiWeight r M)) :=
    ((contDiff_succ_iff_deriv (n := ((1 : ℕ) : WithTop ℕ∞))).mp hcd2).2.2.continuous
  let H : ℝ → ℝ := fun m => phiWeight r M m / omM l t m
  have hH_hd : ∀ m ∈ Set.Icc A B, HasDerivAt H (gStat r M l t m) m := fun m hm => by
    have hmpos : 0 < m := lt_of_lt_of_le hApos hm.1
    exact (hφ_hd m).div (omPhase_derivs_m hl ht hmpos).2.1 (omM_neg hl ht hmpos).ne
  have homM_cont : ContinuousOn (fun m => omM l t m) (Set.Icc A B) := fun m hm =>
    (omPhase_derivs_m hl ht (lt_of_lt_of_le hApos hm.1)).2.1.continuousAt.continuousWithinAt
  have homMM_cont : ContinuousOn (fun m => omMM l t m) (Set.Icc A B) := fun m hm =>
    (omPhase_derivs_m hl ht (lt_of_lt_of_le hApos hm.1)).2.2.1.continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun m => gStat r M l t m) (Set.Icc A B) :=
    ((hφ1_cont.continuousOn.mul homM_cont).sub (hcd2.continuous.continuousOn.mul homMM_cont)).div
      (homM_cont.pow 2) fun m hm => pow_ne_zero 2 (omM_neg hl ht (lt_of_lt_of_le hApos hm.1)).ne
  have hφA : phiWeight r M A = 0 := by simpa using hsm.2.2 0 (by omega) A (Or.inl le_rfl)
  have hφB : phiWeight r M B = 0 := by simpa using hsm.2.2 0 (by omega) B (Or.inr le_rfl)
  have hcongr : b1Fun r M l t = ∫ m in A..B, ((H m * omM l t m : ℝ) : ℂ) * eC (omPhase l t m ^ 2) := by
    unfold b1Fun
    refine intervalIntegral.integral_congr fun m hm => ?_
    rw [Set.uIcc_of_le hAB] at hm
    dsimp only [H]; rw [div_mul_cancel₀ _ (omM_neg hl ht (lt_of_lt_of_le hApos hm.1)).ne]
  rw [hcongr]
  exact ibp_fresnel_step hAB H (fun m => gStat r M l t m) (fun m => omPhase l t m) (fun m => omM l t m)
    hH_hd (fun m hm => (omPhase_derivs_m hl ht (lt_of_lt_of_le hApos hm.1)).1)
    hg_cont homM_cont (by simp [H, hφA]) (by simp [H, hφB])

private lemma norm_b1Fun_le {r : ℕ} (hr : 4 ≤ r) {M T l t : ℝ} (hM : 0 < M) (hT : 0 < T)
    (hl : 0 < l) (ht1 : T ≤ t) :
    ‖b1Fun r M l t‖ ≤ 200 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T) := by
  have htpos : 0 < t := lt_of_lt_of_le hT ht1
  rw [b1Fun_eq_fresnel_ibp hr hM hl htpos, norm_neg]
  set A : ℝ := (4 / 5) * M
  set B : ℝ := (11 / 5) * M
  have hAB : A ≤ B := by dsimp only [A, B]; linarith
  have hsm := phiWeight_smooth_derivs (by omega : 1 ≤ r) hM
  have hr1 : (1 : ℝ) ≤ 10 * (r : ℝ) := by
    have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hbd : ∀ m ∈ Set.uIoc A B,
      ‖(gStat r M l t m : ℂ) * fresnelOmega (omPhase l t m)‖ ≤
        (50 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T)) / M := by
    intro m hm
    rw [Set.uIoc_of_le hAB] at hm
    have hrat := om_ratio_bounds hM hT hl ht1 hm.1.le hm.2
    rcases hrat with ⟨hWpos, hWinv, hMM, _, _, _, _⟩
    have hφ0 : |phiWeight r M m| ≤ 1 := by simpa using hsm.2.1 0 (by omega) m
    have hφ1 : |deriv (phiWeight r M) m| ≤ (10 * (r : ℝ)) / M := by
      simpa [iteratedDeriv_one] using hsm.2.1 1 (by omega) m
    have hg_abs : |gStat r M l t m| ≤ (1 / |omM l t m|) * (|deriv (phiWeight r M) m| + |phiWeight r M m| * (|omMM l t m| / |omM l t m|)) := by
      unfold gStat
      have hne : |omM l t m| ≠ 0 := hWpos.ne'
      have hsub : |(deriv (phiWeight r M) m * omM l t m - phiWeight r M m * omMM l t m) / omM l t m ^ 2| ≤
          |deriv (phiWeight r M) m * omM l t m| / |omM l t m| ^ 2 +
          |phiWeight r M m * omMM l t m| / |omM l t m| ^ 2 := by
        rw [abs_div, abs_pow, ← add_div]
        exact div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)
      have h1 : |deriv (phiWeight r M) m * omM l t m| / |omM l t m| ^ 2 =
          (1 / |omM l t m|) * |deriv (phiWeight r M) m| := by
        rw [abs_mul]; field_simp [hne]
      have h2 : |phiWeight r M m * omMM l t m| / |omM l t m| ^ 2 =
          (1 / |omM l t m|) * (|phiWeight r M m| * (|omMM l t m| / |omM l t m|)) := by
        rw [abs_mul]; field_simp [hne]
      rw [h1, h2] at hsub; linarith only [hsub]
    have hbr : |deriv (phiWeight r M) m| + |phiWeight r M m| * (|omMM l t m| / |omM l t m|) ≤
        (3 * (10 * (r : ℝ))) / M := by
      have h2 : |phiWeight r M m| * (|omMM l t m| / |omM l t m|) ≤ 2 / M := by
        calc _ ≤ 1 * (2 / M) := by gcongr
          _ = 2 / M := one_mul _
      have h2r : 2 / M ≤ 2 * (10 * (r : ℝ)) / M := by
        apply div_le_div_of_nonneg_right _ hM.le; linarith
      have hsum : (10 * (r : ℝ)) / M + 2 * (10 * (r : ℝ)) / M = (3 * (10 * (r : ℝ))) / M := by ring
      linarith
    have hg_le : |gStat r M l t m| ≤ (24 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T)) / M := by
      calc |gStat r M l t m| ≤ (8 * Real.sqrt (M ^ 3 / T)) * ((3 * (10 * (r : ℝ))) / M) :=
            hg_abs.trans (mul_le_mul hWinv hbr (by positivity) (by positivity))
        _ = (24 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T)) / M := by ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |gStat r M l t m| * ‖fresnelOmega (omPhase l t m)‖
        ≤ ((24 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T)) / M) * 2 :=
          mul_le_mul hg_le (norm_fresnelOmega_le _) (norm_nonneg _) (by positivity)
      _ ≤ (50 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T)) / M := by
          have : 0 ≤ (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T) / M := by positivity
          rw [show ((24 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T)) / M) * 2 =
            48 * ((10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T) / M) by ring,
            show (50 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T)) / M =
            50 * ((10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T) / M) by ring]
          linarith
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at hle
  have hlen : B - A ≤ 2 * M := by dsimp only [A, B]; linarith
  calc ‖∫ m in A..B, (gStat r M l t m : ℂ) * fresnelOmega (omPhase l t m)‖
      ≤ ((50 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T)) / M) * (B - A) := hle
    _ ≤ ((50 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T)) / M) * (2 * M) := by gcongr
    _ = 100 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T) := by field_simp [hM.ne']; ring
    _ ≤ 200 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T) := by
        have : 0 ≤ (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T) := by positivity
        linarith

private lemma b1Fun_hasDerivAt_t {r : ℕ} (hr : 4 ≤ r) {M T l t₀ : ℝ} (hM : 0 < M) (hT : 0 < T)
    (hl : 0 < l) (ht₀1 : T ≤ t₀) (ht₀2 : t₀ ≤ 2 * T) :
    HasDerivAt (b1Fun r M l)
      (∫ m in ((4 / 5) * M)..((11 / 5) * M),
        (-(gStatT r M l t₀ m : ℂ) * fresnelOmega (omPhase l t₀ m) -
         ((gStat r M l t₀ m * omT t₀ m : ℝ) : ℂ) * eC (omPhase l t₀ m ^ 2))) t₀ := by
  set A : ℝ := (4 / 5) * M
  set B : ℝ := (11 / 5) * M
  have hAB : A ≤ B := by dsimp only [A, B]; linarith
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hsm := phiWeight_smooth_derivs (by omega : 1 ≤ r) hM
  have hcd2 : ContDiff ℝ (2 : ℕ) (phiWeight r M) := hsm.1.of_le (by exact_mod_cast (show 2 ≤ r - 1 by omega))
  have hφ_cont : Continuous (phiWeight r M) := hcd2.continuous
  have hφ1_cont : Continuous (deriv (phiWeight r M)) :=
    ((contDiff_succ_iff_deriv (n := ((1 : ℕ) : WithTop ℕ∞))).mp hcd2).2.2.continuous
  let F : ℝ → ℝ → ℂ := fun t m => -(gStat r M l t m : ℂ) * fresnelOmega (omPhase l t m)
  let F' : ℝ → ℝ → ℂ := fun t m =>
    -(gStatT r M l t m : ℂ) * fresnelOmega (omPhase l t m) -
      ((gStat r M l t m * omT t m : ℝ) : ℂ) * eC (omPhase l t m ^ 2)
  have hloc : b1Fun r M l =ᶠ[nhds t₀] fun t => ∫ m in A..B, F t m := by
    filter_upwards [eventually_gt_nhds (lt_of_lt_of_le hT ht₀1)] with t ht
    rw [b1Fun_eq_fresnel_ibp hr hM hl ht, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun m _ => by simp [F]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
  let s : Set ℝ := Set.Ioo (T / 2) (3 * T)
  have hs_nhds : s ∈ nhds t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hK_compact : IsCompact (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont_om : ContinuousOn (fun p : ℝ × ℝ => omPhase l p.1 p.2) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) := by
    unfold omPhase
    have hdiv : ContinuousOn (fun p : ℝ × ℝ => p.1 / p.2) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) :=
      continuousOn_fst.div continuousOn_snd fun p hp => (lt_of_lt_of_le hApos hp.2.1).ne'
    exact (Real.continuous_sqrt.comp_continuousOn hdiv).sub
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul continuousOn_snd))
  have hcont_rpow_fst : ∀ e : ℝ, ContinuousOn (fun p : ℝ × ℝ => p.1 ^ e) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) :=
    fun e => continuousOn_fst.rpow_const fun p hp => Or.inl (by linarith [hp.1.1])
  have hcont_rpow_snd : ∀ e : ℝ, ContinuousOn (fun p : ℝ × ℝ => p.2 ^ e) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) :=
    fun e => continuousOn_snd.rpow_const fun p hp => Or.inl (lt_of_lt_of_le hApos hp.2.1).ne'
  have hcont_omM : ContinuousOn (fun p : ℝ × ℝ => omM l p.1 p.2) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) := by
    unfold omM
    exact continuousOn_const.mul (((hcont_rpow_fst _).mul (hcont_rpow_snd _)).add
      (continuousOn_const.mul (hcont_rpow_snd _)))
  have hcont_omMM : ContinuousOn (fun p : ℝ × ℝ => omMM l p.1 p.2) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) := by
    unfold omMM
    exact continuousOn_const.mul (((continuousOn_const.mul (hcont_rpow_fst _)).mul (hcont_rpow_snd _)).add
      (continuousOn_const.mul (hcont_rpow_snd _)))
  have hcont_omT : ContinuousOn (fun p : ℝ × ℝ => omT p.1 p.2) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) := by
    unfold omT
    exact (continuousOn_const.mul (hcont_rpow_fst _)).mul (hcont_rpow_snd _)
  have hcont_omTM : ContinuousOn (fun p : ℝ × ℝ => omTM p.1 p.2) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) := by
    unfold omTM
    exact (continuousOn_const.mul (hcont_rpow_fst _)).mul (hcont_rpow_snd _)
  have hcont_omTMM : ContinuousOn (fun p : ℝ × ℝ => omTMM p.1 p.2) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) := by
    unfold omTMM
    exact (continuousOn_const.mul (hcont_rpow_fst _)).mul (hcont_rpow_snd _)
  have homM_ne : ∀ p ∈ Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B, omM l p.1 p.2 ≠ 0 := fun p hp =>
    (omM_neg hl (by linarith [hp.1.1]) (lt_of_lt_of_le hApos hp.2.1)).ne
  have hcont_g : ContinuousOn (fun p : ℝ × ℝ => gStat r M l p.1 p.2) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) := by
    unfold gStat
    exact (((hφ1_cont.comp_continuousOn continuousOn_snd).mul hcont_omM).sub
      ((hφ_cont.comp_continuousOn continuousOn_snd).mul hcont_omMM)).div (hcont_omM.pow 2)
      fun p hp => pow_ne_zero 2 (homM_ne p hp)
  have hcont_gT : ContinuousOn (fun p : ℝ × ℝ => gStatT r M l p.1 p.2) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) := by
    unfold gStatT
    have ha := ((((hφ1_cont.comp_continuousOn continuousOn_snd).neg).mul hcont_omTM).sub
      ((hφ_cont.comp_continuousOn continuousOn_snd).mul hcont_omTMM)).div (hcont_omM.pow 2)
      fun p hp => pow_ne_zero 2 (homM_ne p hp)
    have hb := ((((continuousOn_const (c := (2 : ℝ)).mul (hφ_cont.comp_continuousOn continuousOn_snd)).mul
      hcont_omMM).mul hcont_omTM)).div (hcont_omM.pow 3)
      fun p hp => pow_ne_zero 3 (homM_ne p hp)
    exact ha.add hb
  have hcont_F' : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Set.Icc (T / 2) (3 * T) ×ˢ Set.Icc A B) := by
    dsimp only [F']
    have ha := ((Complex.continuous_ofReal.comp_continuousOn hcont_gT).neg).mul
      (continuous_fresnelOmega.comp_continuousOn hcont_om)
    have hb := (Complex.continuous_ofReal.comp_continuousOn (hcont_g.mul hcont_omT)).mul
      (continuous_eC.comp_continuousOn (hcont_om.pow 2))
    exact ha.sub hb
  obtain ⟨Kdom, hKdom⟩ := hK_compact.exists_bound_of_continuousOn hcont_F'
  have hcont_F : ∀ t ∈ Set.Icc (T / 2) (3 * T), ContinuousOn (F t) (Set.Icc A B) := by
    intro t ht
    have hcomp := ((((Complex.continuous_ofReal.comp_continuousOn hcont_g).neg).mul
      (continuous_fresnelOmega.comp_continuousOn hcont_om))).comp
      (f := fun m : ℝ => (t, m)) (continuousOn_const.prodMk continuousOn_id)
      (fun m hm => ⟨ht, hm⟩)
    exact hcomp
  have hF_meas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (F t) (volume.restrict (Set.uIoc A B)) := by
    filter_upwards [hs_nhds] with t ht
    rw [Set.uIoc_of_le hAB]
    exact (hcont_F t ⟨ht.1.le, ht.2.le⟩).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F t₀) volume A B := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hAB]; exact hcont_F t₀ ⟨by linarith, by linarith⟩
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Set.uIoc A B)) := by
    rw [Set.uIoc_of_le hAB]
    have hcomp := hcont_F'.comp (f := fun m : ℝ => (t₀, m)) (continuousOn_const.prodMk continuousOn_id)
      (fun m hm => ⟨⟨by linarith, by linarith⟩, hm⟩)
    exact (hcomp.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ m ∂volume, m ∈ Set.uIoc A B → ∀ t ∈ s, ‖F' t m‖ ≤ Kdom := by
    refine Filter.Eventually.of_forall fun m hm t ht => ?_
    rw [Set.uIoc_of_le hAB] at hm
    exact hKdom (t, m) ⟨⟨ht.1.le, ht.2.le⟩, ⟨hm.1.le, hm.2⟩⟩
  have hdiff : ∀ᵐ m ∂volume, m ∈ Set.uIoc A B → ∀ t ∈ s, HasDerivAt (fun x => F x m) (F' t m) t := by
    refine Filter.Eventually.of_forall fun m hm t ht => ?_
    rw [Set.uIoc_of_le hAB] at hm
    have hmpos : 0 < m := lt_of_lt_of_le hApos hm.1.le
    have htpos : 0 < t := by linarith [ht.1]
    have hdt := omPhase_derivs_t hl htpos hmpos
    have hne : omM l t m ≠ 0 := (omM_neg hl htpos hmpos).ne
    have hg_hd : HasDerivAt (fun x => gStat r M l x m) (gStatT r M l t m) t := by
      unfold gStat
      have hnum : HasDerivAt (fun x => deriv (phiWeight r M) m * omM l x m - phiWeight r M m * omMM l x m)
          (deriv (phiWeight r M) m * omTM t m - phiWeight r M m * omTMM t m) t :=
        (hdt.2.1.const_mul _).sub (hdt.2.2.const_mul _)
      have hden : HasDerivAt (fun x => (omM l x m) ^ 2) (2 * omM l t m * omTM t m) t := by
        have hp := hdt.2.1.fun_pow 2; convert hp using 1; ring
      convert hnum.div hden (pow_ne_zero 2 hne) using 1
      unfold gStatT; field_simp [hne]; ring
    have hom_hd : HasDerivAt (fun x => fresnelOmega (omPhase l x m))
        ((omT t m : ℂ) * eC (omPhase l t m ^ 2)) t := by
      have hc := (hasDerivAt_fresnelOmega (omPhase l t m)).scomp t hdt.1
      simpa [Function.comp_def, Complex.real_smul] using hc
    have hmul := (hg_hd.ofReal_comp.neg).mul hom_hd
    convert hmul using 1
    dsimp only [F', Pi.neg_apply]; push_cast; ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff).2

private lemma stat_deriv_pointwise_le {M T R W φ0 φ1 φ2 wmm wmmm wt wtm wtmm : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hR : 1 ≤ R) (hW : 0 < W)
    (hWinv : 1 / W ≤ 8 * Real.sqrt (M ^ 3 / T))
    (hφ0 : |φ0| ≤ 1) (hφ1 : |φ1| ≤ R / M) (hφ2 : |φ2| ≤ R ^ 2 / M ^ 2)
    (hMM : |wmm| / W ≤ 2 / M) (hMMM : |wmmm| / W ≤ 6 / M ^ 2)
    (hT_r : |wt| / W ≤ 3 * M / T) (hTM : |wtm| / W ≤ 1 / (2 * T))
    (hTMM : |wtmm| / W ≤ 1 / (T * M))
    {wm : ℝ} (hwm : |wm| = W) :
    let g := (φ1 * wm - φ0 * wmm) / wm ^ 2
    let gm := (φ2 * wm ^ 2 - 2 * φ1 * wm * wmm - φ0 * wm * wmmm + 2 * φ0 * wmm ^ 2) / wm ^ 3
    let gt := (-φ1 * wtm - φ0 * wtmm) / wm ^ 2 + 2 * φ0 * wmm * wtm / wm ^ 3
    let h2' := (wtm * g + wt * gm) / wm - wt * g * wmm / wm ^ 2
    |h2' - gt| ≤ 1000 * R ^ 2 * Real.sqrt (M ^ 3 / T) / (M * T) := by
  intro g gm gt h2'
  have hWne : W ≠ 0 := hW.ne'
  have hRle : R ≤ R ^ 2 := by nlinarith
  have h1R2 : 1 ≤ R ^ 2 := by nlinarith
  have hg_le : |g| ≤ (3 * R / M) * (1 / W) := by
    have h1 : |g| ≤ (1 / W) * (|φ1| + |φ0| * (|wmm| / W)) := by
      dsimp only [g]; rw [abs_div, abs_pow, hwm]
      have hs : |φ1 * wm - φ0 * wmm| / W ^ 2 ≤ |φ1 * wm| / W ^ 2 + |φ0 * wmm| / W ^ 2 := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)
      have ha : |φ1 * wm| / W ^ 2 = (1 / W) * |φ1| := by rw [abs_mul, hwm]; field_simp [hWne]
      have hb : |φ0 * wmm| / W ^ 2 = (1 / W) * (|φ0| * (|wmm| / W)) := by rw [abs_mul]; field_simp [hWne]
      rw [ha, hb] at hs; linarith only [hs]
    have h2 : |φ1| + |φ0| * (|wmm| / W) ≤ 3 * R / M := by
      have ha : |φ0| * (|wmm| / W) ≤ 2 / M := by calc _ ≤ 1 * (2 / M) := by gcongr
        _ = 2 / M := one_mul _
      have hb : 2 / M ≤ 2 * R / M := div_le_div_of_nonneg_right (by linarith) hM.le
      have hsum : R / M + 2 * R / M = 3 * R / M := by ring
      linarith
    exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (by positivity))
  have hgm_le : |gm| ≤ (20 * R ^ 2 / M ^ 2) * (1 / W) := by
    have h1 : |gm| ≤ (1 / W) * (|φ2| + 2 * |φ1| * (|wmm| / W) + |φ0| * (|wmmm| / W) +
        2 * |φ0| * (|wmm| / W) ^ 2) := by
      dsimp only [gm]; rw [abs_div, abs_pow, hwm]
      have ht1 : |φ2 * wm ^ 2 - 2 * φ1 * wm * wmm - φ0 * wm * wmmm + 2 * φ0 * wmm ^ 2| ≤
          |φ2 * wm ^ 2| + |2 * φ1 * wm * wmm| + |φ0 * wm * wmmm| + |2 * φ0 * wmm ^ 2| := by
        have a := abs_add_le (φ2 * wm ^ 2 - 2 * φ1 * wm * wmm - φ0 * wm * wmmm) (2 * φ0 * wmm ^ 2)
        have b := abs_sub (φ2 * wm ^ 2 - 2 * φ1 * wm * wmm) (φ0 * wm * wmmm)
        have c := abs_sub (φ2 * wm ^ 2) (2 * φ1 * wm * wmm)
        linarith only [a, b, c]
      have hd := div_le_div_of_nonneg_right ht1 (by positivity : 0 ≤ W ^ 3)
      rw [add_div, add_div, add_div] at hd
      have ha : |φ2 * wm ^ 2| / W ^ 3 = (1 / W) * |φ2| := by
        rw [abs_mul, abs_pow, hwm]; field_simp [hWne]
      have hb : |2 * φ1 * wm * wmm| / W ^ 3 = (1 / W) * (2 * |φ1| * (|wmm| / W)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hwm]; field_simp [hWne]
      have hc : |φ0 * wm * wmmm| / W ^ 3 = (1 / W) * (|φ0| * (|wmmm| / W)) := by
        rw [abs_mul, abs_mul, hwm]; field_simp [hWne]
      have hd' : |2 * φ0 * wmm ^ 2| / W ^ 3 = (1 / W) * (2 * |φ0| * (|wmm| / W) ^ 2) := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; field_simp [hWne]
      rw [ha, hb, hc, hd'] at hd; linarith only [hd]
    have h2 : |φ2| + 2 * |φ1| * (|wmm| / W) + |φ0| * (|wmmm| / W) + 2 * |φ0| * (|wmm| / W) ^ 2 ≤
        20 * R ^ 2 / M ^ 2 := by
      have ha : 2 * |φ1| * (|wmm| / W) ≤ 4 * (R ^ 2 / M ^ 2) := by
        calc _ ≤ 2 * (R / M) * (2 / M) := by gcongr
          _ = 4 * (R / M ^ 2) := by ring
          _ ≤ 4 * (R ^ 2 / M ^ 2) := by gcongr
      have hb : |φ0| * (|wmmm| / W) ≤ 6 * (R ^ 2 / M ^ 2) := by
        have hnn : 0 ≤ 6 / M ^ 2 := by positivity
        calc _ ≤ 1 * (6 / M ^ 2) := by gcongr
          _ ≤ R ^ 2 * (6 / M ^ 2) := by nlinarith
          _ = 6 * (R ^ 2 / M ^ 2) := by ring
      have hc : 2 * |φ0| * (|wmm| / W) ^ 2 ≤ 8 * (R ^ 2 / M ^ 2) := by
        have hnn : 0 ≤ 8 / M ^ 2 := by positivity
        calc _ ≤ 2 * 1 * (2 / M) ^ 2 := by gcongr
          _ = 8 / M ^ 2 := by ring
          _ ≤ R ^ 2 * (8 / M ^ 2) := by nlinarith
          _ = 8 * (R ^ 2 / M ^ 2) := by ring
      have hnn : 0 ≤ R ^ 2 / M ^ 2 := by positivity
      rw [show 20 * R ^ 2 / M ^ 2 = 20 * (R ^ 2 / M ^ 2) by ring]
      linarith only [hφ2, ha, hb, hc, hnn]
    exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (by positivity))
  have hgt_le : |gt| ≤ (4 * R ^ 2 / (M * T)) * (1 / W) := by
    have h1 : |gt| ≤ (1 / W) * (|φ1| * (|wtm| / W) + |φ0| * (|wtmm| / W) +
        2 * |φ0| * (|wmm| / W) * (|wtm| / W)) := by
      dsimp only [gt]
      have hs := abs_add_le ((-φ1 * wtm - φ0 * wtmm) / wm ^ 2) (2 * φ0 * wmm * wtm / wm ^ 3)
      have ha : |(-φ1 * wtm - φ0 * wtmm) / wm ^ 2| ≤ (1 / W) * (|φ1| * (|wtm| / W) + |φ0| * (|wtmm| / W)) := by
        rw [abs_div, abs_pow, hwm]
        have htri : |-φ1 * wtm - φ0 * wtmm| ≤ |φ1| * |wtm| + |φ0| * |wtmm| := by
          have := abs_sub (-φ1 * wtm) (φ0 * wtmm)
          rw [abs_mul, abs_neg, abs_mul] at this; exact this
        have hdiv := div_le_div_of_nonneg_right htri (sq_nonneg W)
        calc |-φ1 * wtm - φ0 * wtmm| / W ^ 2 ≤ (|φ1| * |wtm| + |φ0| * |wtmm|) / W ^ 2 := hdiv
          _ = (1 / W) * (|φ1| * (|wtm| / W) + |φ0| * (|wtmm| / W)) := by field_simp [hWne]
      have hb : |2 * φ0 * wmm * wtm / wm ^ 3| = (1 / W) * (2 * |φ0| * (|wmm| / W) * (|wtm| / W)) := by
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), hwm]
        field_simp [hWne]
      rw [hb] at hs; linarith only [hs, ha]
    have h2 : |φ1| * (|wtm| / W) + |φ0| * (|wtmm| / W) + 2 * |φ0| * (|wmm| / W) * (|wtm| / W) ≤
        4 * R ^ 2 / (M * T) := by
      have ha : |φ1| * (|wtm| / W) ≤ (1 / 2) * (R ^ 2 / (M * T)) := by
        calc _ ≤ (R / M) * (1 / (2 * T)) := by gcongr
          _ = (1 / 2) * (R / (M * T)) := by ring
          _ ≤ (1 / 2) * (R ^ 2 / (M * T)) := by gcongr
      have hb : |φ0| * (|wtmm| / W) ≤ R ^ 2 / (M * T) := by
        have hnn : 0 ≤ 1 / (M * T) := by positivity
        calc _ ≤ 1 * (1 / (T * M)) := by gcongr
          _ = 1 / (M * T) := by ring
          _ ≤ R ^ 2 * (1 / (M * T)) := by nlinarith
          _ = R ^ 2 / (M * T) := by ring
      have hc : 2 * |φ0| * (|wmm| / W) * (|wtm| / W) ≤ 2 * (R ^ 2 / (M * T)) := by
        have hnn : 0 ≤ 2 / (M * T) := by positivity
        calc _ ≤ 2 * 1 * (2 / M) * (1 / (2 * T)) := by gcongr
          _ = 2 / (M * T) := by ring
          _ ≤ R ^ 2 * (2 / (M * T)) := by nlinarith
          _ = 2 * (R ^ 2 / (M * T)) := by ring
      have hnn : 0 ≤ R ^ 2 / (M * T) := by positivity
      rw [show 4 * R ^ 2 / (M * T) = 4 * (R ^ 2 / (M * T)) by ring]
      linarith only [ha, hb, hc, hnn]
    exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (by positivity))
  have hh2_le : |h2'| ≤ (80 * R ^ 2 / (M * T)) * (1 / W) := by
    have h1 : |h2'| ≤ (|wtm| / W) * |g| + (|wt| / W) * |gm| + (|wt| / W) * (|wmm| / W) * |g| := by
      dsimp only [h2']
      have ha := abs_sub ((wtm * g + wt * gm) / wm) (wt * g * wmm / wm ^ 2)
      have hb : |(wtm * g + wt * gm) / wm| ≤ (|wtm| / W) * |g| + (|wt| / W) * |gm| := by
        rw [abs_div, hwm]
        calc |wtm * g + wt * gm| / W ≤ (|wtm * g| + |wt * gm|) / W :=
              div_le_div_of_nonneg_right (abs_add_le _ _) hW.le
          _ = (|wtm| / W) * |g| + (|wt| / W) * |gm| := by rw [abs_mul, abs_mul]; ring
      have hc : |wt * g * wmm / wm ^ 2| = (|wt| / W) * (|wmm| / W) * |g| := by
        rw [abs_div, abs_mul, abs_mul, abs_pow, hwm]; ring
      rw [hc] at ha; linarith only [ha, hb]
    have ha : (|wtm| / W) * |g| ≤ (2 * R ^ 2 / (M * T)) * (1 / W) := by
      calc _ ≤ (1 / (2 * T)) * ((3 * R / M) * (1 / W)) := by gcongr
        _ = (3 / 2) * (R / (M * T) * (1 / W)) := by ring
        _ ≤ 2 * (R ^ 2 / (M * T) * (1 / W)) := by
            have h1 : R / (M * T) * (1 / W) ≤ R ^ 2 / (M * T) * (1 / W) := by gcongr
            have h2 : 0 ≤ R ^ 2 / (M * T) * (1 / W) := by positivity
            linarith
        _ = (2 * R ^ 2 / (M * T)) * (1 / W) := by ring
    have hb : (|wt| / W) * |gm| ≤ (60 * R ^ 2 / (M * T)) * (1 / W) := by
      calc _ ≤ (3 * M / T) * ((20 * R ^ 2 / M ^ 2) * (1 / W)) := by gcongr
        _ = (60 * R ^ 2 / (M * T)) * (1 / W) := by field_simp [hM.ne', hT.ne', hWne]; ring
    have hc : (|wt| / W) * (|wmm| / W) * |g| ≤ (18 * R ^ 2 / (M * T)) * (1 / W) := by
      calc _ ≤ (3 * M / T) * (2 / M) * ((3 * R / M) * (1 / W)) := by gcongr
        _ = (18 * R / (M * T)) * (1 / W) := by field_simp [hM.ne', hT.ne', hWne]; ring
        _ ≤ (18 * R ^ 2 / (M * T)) * (1 / W) := by gcongr
    have hnn : 0 ≤ R ^ 2 / (M * T) * (1 / W) := by positivity
    calc |h2'| ≤ (2 * R ^ 2 / (M * T)) * (1 / W) + (60 * R ^ 2 / (M * T)) * (1 / W) +
          (18 * R ^ 2 / (M * T)) * (1 / W) := by linarith only [h1, ha, hb, hc]
      _ = (80 * R ^ 2 / (M * T)) * (1 / W) := by ring
  calc |h2' - gt| ≤ |h2'| + |gt| := abs_sub _ _
    _ ≤ (84 * R ^ 2 / (M * T)) * (1 / W) := by
        rw [show (84 * R ^ 2 / (M * T)) * (1 / W) =
          (80 * R ^ 2 / (M * T)) * (1 / W) + (4 * R ^ 2 / (M * T)) * (1 / W) by ring]
        linarith only [hh2_le, hgt_le]
    _ ≤ (84 * R ^ 2 / (M * T)) * (8 * Real.sqrt (M ^ 3 / T)) := by gcongr
    _ = 672 * (R ^ 2 * Real.sqrt (M ^ 3 / T) / (M * T)) := by ring
    _ ≤ 1000 * R ^ 2 * Real.sqrt (M ^ 3 / T) / (M * T) := by
        have hnn : 0 ≤ R ^ 2 * Real.sqrt (M ^ 3 / T) / (M * T) := by positivity
        rw [show 1000 * R ^ 2 * Real.sqrt (M ^ 3 / T) / (M * T) =
          1000 * (R ^ 2 * Real.sqrt (M ^ 3 / T) / (M * T)) by ring]
        linarith

private lemma b1Fun_lipschitz {r : ℕ} (hr : 4 ≤ r) {M T l : ℝ} (hM : 0 < M) (hT : 0 < T)
    (hl : 0 < l) {t₁ t₂ : ℝ} (ht₁ : T ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ 2 * T) :
    ‖b1Fun r M l t₂ - b1Fun r M l t₁‖ ≤
      4000 * (10 * (r : ℝ)) ^ 2 * Real.sqrt (M ^ 3 / T) * (t₂ - t₁) / T := by
  set A : ℝ := (4 / 5) * M
  set B : ℝ := (11 / 5) * M
  have hAB : A ≤ B := by dsimp only [A, B]; linarith
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hsm := phiWeight_smooth_derivs (by omega : 1 ≤ r) hM
  set φ : ℝ → ℝ := phiWeight r M
  set φ1 : ℝ → ℝ := deriv φ
  set φ2 : ℝ → ℝ := deriv φ1
  have hcd3 : ContDiff ℝ (3 : ℕ) φ := hsm.1.of_le (by exact_mod_cast (show 3 ≤ r - 1 by omega))
  have hφ_hd : ∀ m, HasDerivAt φ (φ1 m) m := fun m => (hcd3.differentiable (by norm_num) m).hasDerivAt
  have hcd2_1 : ContDiff ℝ (2 : ℕ) φ1 :=
    ((contDiff_succ_iff_deriv (n := ((2 : ℕ) : WithTop ℕ∞))).mp hcd3).2.2
  have hφ1_hd : ∀ m, HasDerivAt φ1 (φ2 m) m := fun m => (hcd2_1.differentiable (by norm_num) m).hasDerivAt
  have hφ2_cont : Continuous φ2 :=
    ((contDiff_succ_iff_deriv (n := ((1 : ℕ) : WithTop ℕ∞))).mp hcd2_1).2.2.continuous
  have hr1 : (1 : ℝ) ≤ 10 * (r : ℝ) := by
    have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hφ0A : φ A = 0 := by simpa [φ] using hsm.2.2 0 (by omega) A (Or.inl le_rfl)
  have hφ0B : φ B = 0 := by simpa [φ] using hsm.2.2 0 (by omega) B (Or.inr le_rfl)
  have hφ1A : φ1 A = 0 := by simpa [φ1, φ, iteratedDeriv_one] using hsm.2.2 1 (by omega) A (Or.inl le_rfl)
  have hφ1B : φ1 B = 0 := by simpa [φ1, φ, iteratedDeriv_one] using hsm.2.2 1 (by omega) B (Or.inr le_rfl)
  let D : ℝ → ℂ := fun t => ∫ m in A..B,
    (-(gStatT r M l t m : ℂ) * fresnelOmega (omPhase l t m) -
     ((gStat r M l t m * omT t m : ℝ) : ℂ) * eC (omPhase l t m ^ 2))
  have hD_bd : ∀ t ∈ Set.Icc T (2 * T),
      ‖D t‖ ≤ 4000 * (10 * (r : ℝ)) ^ 2 * Real.sqrt (M ^ 3 / T) / T := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hT ht.1
    let gm : ℝ → ℝ := fun m =>
      (φ2 m * omM l t m ^ 2 - 2 * φ1 m * omM l t m * omMM l t m -
        φ m * omM l t m * omMMM l t m + 2 * φ m * omMM l t m ^ 2) / omM l t m ^ 3
    let H2 : ℝ → ℝ := fun m => gStat r M l t m * omT t m / omM l t m
    let H2' : ℝ → ℝ := fun m =>
      (omTM t m * gStat r M l t m + omT t m * gm m) / omM l t m -
        omT t m * gStat r M l t m * omMM l t m / omM l t m ^ 2
    have hg_hd : ∀ m ∈ Set.Icc A B, HasDerivAt (fun x => gStat r M l t x) (gm m) m := by
      intro m hm
      have hmpos : 0 < m := lt_of_lt_of_le hApos hm.1
      have hd := omPhase_derivs_m hl htpos hmpos
      have hne : omM l t m ≠ 0 := (omM_neg hl htpos hmpos).ne
      unfold gStat
      have hnum := ((hφ1_hd m).mul hd.2.1).sub ((hφ_hd m).mul hd.2.2.1)
      have hden : HasDerivAt (fun x => omM l t x ^ 2) (2 * omM l t m * omMM l t m) m := by
        have hp := hd.2.1.fun_pow 2; convert hp using 1; ring
      convert hnum.div hden (pow_ne_zero 2 hne) using 1
      dsimp only [gm, φ, φ1, φ2, Pi.sub_apply, Pi.mul_apply]; field_simp [hne]; ring
    have hH2_hd : ∀ m ∈ Set.Icc A B, HasDerivAt H2 (H2' m) m := by
      intro m hm
      have hmpos : 0 < m := lt_of_lt_of_le hApos hm.1
      have hd := omPhase_derivs_m hl htpos hmpos
      have hne : omM l t m ≠ 0 := (omM_neg hl htpos hmpos).ne
      have hnum := (hg_hd m hm).mul hd.2.2.2
      convert hnum.div hd.2.1 hne using 1
      dsimp only [H2', Pi.mul_apply]; field_simp [hne]; ring
    have hrpow_c : ∀ e : ℝ, ContinuousOn (fun m : ℝ => m ^ e) (Set.Icc A B) :=
      fun e => continuousOn_id.rpow_const fun m hm => Or.inl (lt_of_lt_of_le hApos hm.1).ne'
    have homM_c : ContinuousOn (fun m => omM l t m) (Set.Icc A B) := fun m hm =>
      (omPhase_derivs_m hl htpos (lt_of_lt_of_le hApos hm.1)).2.1.continuousAt.continuousWithinAt
    have homMM_c : ContinuousOn (fun m => omMM l t m) (Set.Icc A B) := fun m hm =>
      (omPhase_derivs_m hl htpos (lt_of_lt_of_le hApos hm.1)).2.2.1.continuousAt.continuousWithinAt
    have homMMM_c : ContinuousOn (fun m => omMMM l t m) (Set.Icc A B) := by
      unfold omMMM
      exact continuousOn_const.mul
        ((continuousOn_const.mul (hrpow_c _)).add (continuousOn_const.mul (hrpow_c _)))
    have homT_c : ContinuousOn (fun m => omT t m) (Set.Icc A B) := fun m hm =>
      (omPhase_derivs_m hl htpos (lt_of_lt_of_le hApos hm.1)).2.2.2.continuousAt.continuousWithinAt
    have homTM_c : ContinuousOn (fun m => omTM t m) (Set.Icc A B) := by
      unfold omTM
      exact continuousOn_const.mul (hrpow_c _)
    have hg_c : ContinuousOn (fun m => gStat r M l t m) (Set.Icc A B) := fun m hm =>
      (hg_hd m hm).continuousAt.continuousWithinAt
    have hgm_c : ContinuousOn gm (Set.Icc A B) := by
      dsimp only [gm]
      have ha := (hφ2_cont.continuousOn.mul (homM_c.pow 2))
      have hb := ((continuousOn_const (c := (2 : ℝ)).mul hcd2_1.continuous.continuousOn).mul homM_c).mul homMM_c
      have hc := (hcd3.continuous.continuousOn.mul homM_c).mul homMMM_c
      have hd := (continuousOn_const (c := (2 : ℝ)).mul hcd3.continuous.continuousOn).mul (homMM_c.pow 2)
      exact (((ha.sub hb).sub hc).add hd).div (homM_c.pow 3)
        fun m hm => pow_ne_zero 3 (omM_neg hl htpos (lt_of_lt_of_le hApos hm.1)).ne
    have hH2'_c : ContinuousOn H2' (Set.Icc A B) := by
      dsimp only [H2']
      have ha := ((homTM_c.mul hg_c).add (homT_c.mul hgm_c)).div homM_c
        fun m hm => (omM_neg hl htpos (lt_of_lt_of_le hApos hm.1)).ne
      have hb := ((homT_c.mul hg_c).mul homMM_c).div (homM_c.pow 2)
        fun m hm => pow_ne_zero 2 (omM_neg hl htpos (lt_of_lt_of_le hApos hm.1)).ne
      exact ha.sub hb
    have hibp2 : ∫ m in A..B, ((gStat r M l t m * omT t m : ℝ) : ℂ) * eC (omPhase l t m ^ 2) =
        -∫ m in A..B, (H2' m : ℂ) * fresnelOmega (omPhase l t m) := by
      have hcongr : ∫ m in A..B, ((gStat r M l t m * omT t m : ℝ) : ℂ) * eC (omPhase l t m ^ 2) =
          ∫ m in A..B, ((H2 m * omM l t m : ℝ) : ℂ) * eC (omPhase l t m ^ 2) := by
        refine intervalIntegral.integral_congr fun m hm => ?_
        rw [Set.uIcc_of_le hAB] at hm
        dsimp only [H2]; rw [div_mul_cancel₀ _ (omM_neg hl htpos (lt_of_lt_of_le hApos hm.1)).ne]
      rw [hcongr]
      exact ibp_fresnel_step hAB H2 H2' (fun m => omPhase l t m) (fun m => omM l t m)
        hH2_hd (fun m hm => (omPhase_derivs_m hl htpos (lt_of_lt_of_le hApos hm.1)).1)
        hH2'_c homM_c
        (by dsimp only [H2, gStat]; change ((φ1 A * omM l t A - φ A * omMM l t A) / omM l t A ^ 2) * omT t A / omM l t A = 0; simp [hφ0A, hφ1A])
        (by dsimp only [H2, gStat]; change ((φ1 B * omM l t B - φ B * omMM l t B) / omM l t B ^ 2) * omT t B / omM l t B = 0; simp [hφ0B, hφ1B])
    have hom_c : ContinuousOn (fun m => omPhase l t m) (Set.Icc A B) := fun m hm =>
      (omPhase_derivs_m hl htpos (lt_of_lt_of_le hApos hm.1)).1.continuousAt.continuousWithinAt
    have hterm1_int : IntervalIntegrable (fun m => -(gStatT r M l t m : ℂ) * fresnelOmega (omPhase l t m)) volume A B := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hAB]
      have homTMM_c : ContinuousOn (fun m => omTMM t m) (Set.Icc A B) := by
        unfold omTMM
        exact continuousOn_const.mul (hrpow_c _)
      have hgT_c : ContinuousOn (fun m => gStatT r M l t m) (Set.Icc A B) := by
        unfold gStatT
        have ha := ((hcd2_1.continuous.continuousOn.neg.mul homTM_c).sub
          (hcd3.continuous.continuousOn.mul homTMM_c)).div (homM_c.pow 2)
          fun m hm => pow_ne_zero 2 (omM_neg hl htpos (lt_of_lt_of_le hApos hm.1)).ne
        have hb := (((continuousOn_const (c := (2 : ℝ)).mul hcd3.continuous.continuousOn).mul
          homMM_c).mul homTM_c).div (homM_c.pow 3)
          fun m hm => pow_ne_zero 3 (omM_neg hl htpos (lt_of_lt_of_le hApos hm.1)).ne
        exact ha.add hb
      exact (Complex.continuous_ofReal.comp_continuousOn hgT_c).neg.mul
        (continuous_fresnelOmega.comp_continuousOn hom_c)
    have hterm2_int : IntervalIntegrable (fun m => ((gStat r M l t m * omT t m : ℝ) : ℂ) * eC (omPhase l t m ^ 2)) volume A B := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hAB]
      exact (Complex.continuous_ofReal.comp_continuousOn (hg_c.mul homT_c)).mul
        (continuous_eC.comp_continuousOn (hom_c.pow 2))
    have hH2'_int : IntervalIntegrable (fun m => (H2' m : ℂ) * fresnelOmega (omPhase l t m)) volume A B := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hAB]
      exact (Complex.continuous_ofReal.comp_continuousOn hH2'_c).mul
        (continuous_fresnelOmega.comp_continuousOn hom_c)
    have hD_eq : D t = ∫ m in A..B, ((H2' m - gStatT r M l t m : ℝ) : ℂ) * fresnelOmega (omPhase l t m) := by
      dsimp only [D]
      rw [intervalIntegral.integral_sub hterm1_int hterm2_int, hibp2, sub_neg_eq_add,
        ← intervalIntegral.integral_add hterm1_int hH2'_int]
      refine intervalIntegral.integral_congr fun m _ => by push_cast; ring
    rw [hD_eq]
    have hpt_bd : ∀ m ∈ Set.uIoc A B,
        ‖((H2' m - gStatT r M l t m : ℝ) : ℂ) * fresnelOmega (omPhase l t m)‖ ≤
          2000 * (10 * (r : ℝ)) ^ 2 * Real.sqrt (M ^ 3 / T) / (M * T) := by
      intro m hm
      rw [Set.uIoc_of_le hAB] at hm
      have hrat := om_ratio_bounds hM hT hl ht.1 hm.1.le hm.2
      rcases hrat with ⟨hWpos, hWinv, hMM, hMMM, hTr, hTM, hTMM⟩
      have hφ0 : |φ m| ≤ 1 := by simpa [φ] using hsm.2.1 0 (by omega) m
      have hφ1 : |φ1 m| ≤ (10 * (r : ℝ)) / M := by
        simpa [φ1, φ, iteratedDeriv_one] using hsm.2.1 1 (by omega) m
      have hφ2 : |φ2 m| ≤ (10 * (r : ℝ)) ^ 2 / M ^ 2 := by
        have h2eq : φ2 m = iteratedDeriv 2 φ m := by rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [h2eq]; exact hsm.2.1 2 (by omega) m
      have hstat := stat_deriv_pointwise_le hM hT hr1 hWpos hWinv hφ0 hφ1 hφ2
        hMM hMMM hTr hTM hTMM (wm := omM l t m) rfl
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |H2' m - gStatT r M l t m| * ‖fresnelOmega (omPhase l t m)‖
          ≤ (1000 * (10 * (r : ℝ)) ^ 2 * Real.sqrt (M ^ 3 / T) / (M * T)) * 2 :=
            mul_le_mul hstat (norm_fresnelOmega_le _) (norm_nonneg _) (by positivity)
        _ = 2000 * (10 * (r : ℝ)) ^ 2 * Real.sqrt (M ^ 3 / T) / (M * T) := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
    rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at hint_le
    have hlen : B - A ≤ 2 * M := by dsimp only [A, B]; linarith
    calc _ ≤ (2000 * (10 * (r : ℝ)) ^ 2 * Real.sqrt (M ^ 3 / T) / (M * T)) * (B - A) := hint_le
      _ ≤ (2000 * (10 * (r : ℝ)) ^ 2 * Real.sqrt (M ^ 3 / T) / (M * T)) * (2 * M) := by gcongr
      _ = 4000 * (10 * (r : ℝ)) ^ 2 * Real.sqrt (M ^ 3 / T) / T := by
          field_simp [hM.ne', hT.ne']; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := b1Fun r M l) (f' := D) (s := Set.Icc T (2 * T))
    (fun t ht => (b1Fun_hasDerivAt_t hr hM hT hl ht.1 ht.2).hasDerivWithinAt)
    hD_bd (convex_Icc T (2 * T)) ⟨ht₁, h12.trans ht₂⟩ ⟨ht₁.trans h12, ht₂⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] at hmvt
  simpa [div_mul_eq_mul_div] using hmvt

/-! ### 4. Poisson summation for `phiSum` and Lemma 3 -/

def phiOrder (ε : ℝ) : ℕ := ⌈2 / ε⌉₊ + 4

def phiSum (r : ℕ) (M t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (3 * ⌈M⌉₊), (phiWeight r M (m : ℝ) : ℂ) * eC (t / (m : ℝ))

private def phiIntegrand (r : ℕ) (M t : ℝ) (x : ℝ) : ℂ :=
  if x ≤ 0 then 0 else (phiWeight r M x : ℂ) * eC (t / x)

private lemma continuous_phiIntegrand {r : ℕ} (hr : 1 ≤ r) {M t : ℝ} (hM : 2 ≤ M) :
    Continuous (phiIntegrand r M t) := by
  have hMpos : 0 < M := by linarith
  have hsm := phiWeight_smooth_derivs hr hMpos
  have hφ_cont : Continuous (phiWeight r M) := hsm.1.continuous
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : 0 < x
  · have hloc : phiIntegrand r M t =ᶠ[nhds x] fun y => (phiWeight r M y : ℂ) * eC (t / y) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp [phiIntegrand, not_le.mpr hy]
    refine ContinuousAt.congr ?_ hloc.symm
    exact (Complex.continuous_ofReal.comp hφ_cont).continuousAt.mul
      (continuous_eC.continuousAt.comp (continuousAt_const.div continuousAt_id hx.ne'))
  · push Not at hx
    have hlt : x < (4 / 5) * M := by linarith
    have hloc : phiIntegrand r M t =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      unfold phiIntegrand
      split_ifs
      · rfl
      · have h0 : phiWeight r M y = 0 := by simpa using hsm.2.2 0 (by omega) y (Or.inl hy.le)
        simp [h0]
    exact continuousAt_const.congr hloc.symm

private lemma phiIntegrand_zero_outside {r : ℕ} (hr : 1 ≤ r) {M t x : ℝ} (hM : 2 ≤ M)
    (hx : x ≤ (4 / 5) * M ∨ (11 / 5) * M ≤ x) : phiIntegrand r M t x = 0 := by
  have hsm := phiWeight_smooth_derivs hr (by linarith : 0 < M)
  unfold phiIntegrand
  split_ifs
  · rfl
  · have h0 : phiWeight r M x = 0 := by simpa using hsm.2.2 0 (by omega) x hx
    simp [h0]

private lemma fourier_phiIntegrand_eq {r : ℕ} (hr : 1 ≤ r) {M t : ℝ} (hM : 2 ≤ M) (n : ℤ) :
    𝓕 (phiIntegrand r M t) (n : ℝ) =
      ∫ m in ((4 / 5) * M)..((11 / 5) * M), (phiWeight r M m : ℂ) * eC (t / m + ((-n : ℤ) : ℝ) * m) := by
  set A : ℝ := (4 / 5) * M
  set B : ℝ := (11 / 5) * M
  have hAB : A ≤ B := by dsimp only [A, B]; linarith
  have hApos : 0 < A := by dsimp only [A]; linarith
  rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le hAB]
  have hsupp : ∀ v : ℝ, v ∉ Set.Ioc A B →
      Complex.exp (↑(-2 * Real.pi * v * (n : ℝ)) * Complex.I) • phiIntegrand r M t v = 0 := by
    intro v hv
    have hout : v ≤ A ∨ B ≤ v := by
      by_contra hcon; push Not at hcon; exact hv ⟨hcon.1, hcon.2.le⟩
    rw [phiIntegrand_zero_outside hr hM hout, smul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  have hvpos : 0 < v := lt_trans hApos hv.1
  simp only [smul_eq_mul, phiIntegrand, not_le.mpr hvpos, ↓reduceIte]
  have hexp : Complex.exp (↑(-2 * Real.pi * v * (n : ℝ)) * Complex.I) = eC (((-n : ℤ) : ℝ) * v) := by
    unfold eC; congr 1; push_cast; ring
  rw [hexp, eC_add]; ring

private lemma tsum_phiIntegrand_eq_phiSum {r : ℕ} (hr : 1 ≤ r) {M t : ℝ} (hM : 2 ≤ M) :
    ∑' n : ℤ, phiIntegrand r M t (0 + (n : ℝ)) = phiSum r M t := by
  let S : Finset ℤ := (Finset.Icc 1 (3 * ⌈M⌉₊)).map ⟨Int.ofNat, Int.ofNat_injective⟩
  have hsupp : ∀ n : ℤ, n ∉ S → phiIntegrand r M t (0 + (n : ℝ)) = 0 := by
    intro n hn
    rw [zero_add]
    refine phiIntegrand_zero_outside hr hM ?_
    by_contra hcon; push Not at hcon
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have hn_pos : 1 ≤ n := by exact_mod_cast hn_ge1
    have hn_le_ceil : (n : ℝ) ≤ ((3 * ⌈M⌉₊ : ℕ) : ℝ) := by
      have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
      push_cast; linarith
    have hn_nat_le : n.toNat ≤ 3 * ⌈M⌉₊ := by
      have h1 : (n.toNat : ℝ) = (n : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      exact_mod_cast (h1.le.trans hn_le_ceil)
    have hmem : n ∈ S := by
      rw [Finset.mem_map]
      refine ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, hn_nat_le⟩, ?_⟩
      dsimp only [Function.Embedding.coeFn_mk]
      exact Int.toNat_of_nonneg (by omega)
    exact hn hmem
  rw [tsum_eq_sum hsupp, Finset.sum_map]
  unfold phiSum
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  simp [phiIntegrand, not_le.mpr hmpos]

private lemma tsum_inv_sq_int_le :
    Summable (fun ℓ : ℤ => if ℓ = 0 then (0 : ℝ) else 1 / (ℓ : ℝ) ^ 2) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hnat.of_nonneg_of_le (fun n => by split_ifs <;> positivity) fun n => ?_
    split_ifs
    · positivity
    · simp
  · refine hnat.of_nonneg_of_le (fun n => by split_ifs <;> positivity) fun n => ?_
    split_ifs
    · positivity
    · simp

theorem lemma3_poisson_b (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M T : ℝ), 2 ≤ M → M ^ (1 + ε) ≤ T →
        ∃ b : ℝ → ℕ → ℂ,
          (∀ t ∈ Set.Ioc T (2 * T),
            ∀ ℓ ∈ Finset.Ioc ⌊T / (5 * M ^ 2)⌋₊ ⌊5 * T / M ^ 2⌋₊, ‖b t ℓ‖ ≤ C) ∧
          (∀ ℓ ∈ Finset.Ioc ⌊T / (5 * M ^ 2)⌋₊ ⌊5 * T / M ^ 2⌋₊,
            ∀ t₁ t₂ : ℝ, T < t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * T →
              ‖b t₂ ℓ - b t₁ ℓ‖ ≤ C * (t₂ - t₁) / T) ∧
          (∀ t ∈ Set.Ioc T (2 * T),
            ‖phiSum (phiOrder ε) M t -
              ((Real.sqrt (M ^ 3 / T) : ℝ) : ℂ) *
                ∑ ℓ ∈ Finset.Ioc ⌊T / (5 * M ^ 2)⌋₊ ⌊5 * T / M ^ 2⌋₊,
                  b t ℓ * eC (2 * Real.sqrt ((ℓ : ℝ) * t))‖ ≤ C / M) := by
  let r : ℕ := phiOrder ε
  let p : ℕ := ⌈2 / ε⌉₊ + 2
  have hr4 : 4 ≤ r := by dsimp only [r, phiOrder]; omega
  have hpr : p ≤ r - 1 := by dsimp only [p, r, phiOrder]; omega
  let S2 : ℝ := ∑' ℓ : ℤ, if ℓ = 0 then (0 : ℝ) else (1 : ℝ) / (ℓ : ℝ) ^ 2
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun ℓ => by split_ifs <;> positivity
  let C0 : ℝ := 2 * (6 * (((p : ℝ) + 2) ^ 2)) ^ p * (10 * (r : ℝ)) ^ p
  let C2 : ℝ := 10 ^ 12 * (10 * (r : ℝ)) ^ 2
  let Cstat : ℝ := 4000 * (10 * (r : ℝ)) ^ 2
  let C : ℝ := max (C0 + C2 * S2) Cstat + 1
  have hCpos : 0 < C := by
    have h1 : 0 ≤ C0 := by positivity
    have h2 : 0 ≤ C2 := by positivity
    have h3 : 0 ≤ Cstat := by positivity
    dsimp only [C]; linarith [le_max_right (C0 + C2 * S2) Cstat]
  refine ⟨C, hCpos, fun M T hM hMT => ?_⟩
  have hMpos : 0 < M := by linarith
  have hTpos : 0 < T := lt_of_lt_of_le (Real.rpow_pos_of_pos hMpos _) hMT
  have hsq_pos : 0 < Real.sqrt (M ^ 3 / T) := Real.sqrt_pos.mpr (by positivity)
  let b : ℝ → ℕ → ℂ := fun t ℓ => (((Real.sqrt (M ^ 3 / T))⁻¹ : ℝ) : ℂ) * b1Fun r M (ℓ : ℝ) t
  refine ⟨b, ?_, ?_, ?_⟩
  · -- 1. Uniform bound `‖b t ℓ‖ ≤ C`
    intro t ht ℓ hℓ
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
      have : 0 < ℓ := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hℓ).1
      exact_mod_cast this
    have hb1 := norm_b1Fun_le hr4 hMpos hTpos hℓpos ht.1.le
    have hr1 : (1 : ℝ) ≤ 10 * (r : ℝ) := by
      have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
      linarith
    dsimp only [b]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq_pos)]
    calc (Real.sqrt (M ^ 3 / T))⁻¹ * ‖b1Fun r M (ℓ : ℝ) t‖
        ≤ (Real.sqrt (M ^ 3 / T))⁻¹ * (200 * (10 * (r : ℝ)) * Real.sqrt (M ^ 3 / T)) := by gcongr
      _ = 200 * (10 * (r : ℝ)) := by field_simp [hsq_pos.ne']
      _ ≤ Cstat := by dsimp only [Cstat]; nlinarith
      _ ≤ C := by dsimp only [C]; linarith [le_max_right (C0 + C2 * S2) Cstat]
  · -- 2. Lipschitz bound in `t`
    intro ℓ hℓ t₁ t₂ ht₁ h12 ht₂
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
      have : 0 < ℓ := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hℓ).1
      exact_mod_cast this
    have hlip := b1Fun_lipschitz hr4 hMpos hTpos hℓpos ht₁.le h12 ht₂
    dsimp only [b]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq_pos)]
    calc (Real.sqrt (M ^ 3 / T))⁻¹ * ‖b1Fun r M (ℓ : ℝ) t₂ - b1Fun r M (ℓ : ℝ) t₁‖
        ≤ (Real.sqrt (M ^ 3 / T))⁻¹ *
            (4000 * (10 * (r : ℝ)) ^ 2 * Real.sqrt (M ^ 3 / T) * (t₂ - t₁) / T) := by gcongr
      _ = Cstat * (t₂ - t₁) / T := by dsimp only [Cstat]; field_simp [hsq_pos.ne', hTpos.ne']
      _ ≤ C * (t₂ - t₁) / T := by
          have hCstat : Cstat ≤ C := by dsimp only [C]; linarith [le_max_right (C0 + C2 * S2) Cstat]
          have hnn : 0 ≤ t₂ - t₁ := sub_nonneg.mpr h12
          gcongr
  · -- 3. Poisson summation + tail error bound `≤ C / M`
    intro t ht
    have htpos : 0 < t := lt_trans hTpos ht.1
    let I : ℤ → ℂ := fun ℓ =>
      ∫ m in ((4 / 5) * M)..((11 / 5) * M), (phiWeight r M m : ℂ) * eC (t / m + (ℓ : ℝ) * m)
    let L : ℕ := ⌊T / (5 * M ^ 2)⌋₊
    let L1 : ℕ := ⌊5 * T / M ^ 2⌋₊
    let Smain : Finset ℤ := (Finset.Ioc L L1).map ⟨Int.ofNat, Int.ofNat_injective⟩
    have houtside : ∀ ℓ : ℤ, ℓ ∉ Smain → (ℓ : ℝ) ≤ T / (5 * M ^ 2) ∨ 5 * T / M ^ 2 < (ℓ : ℝ) := by
      intro ℓ hℓ
      by_contra hcon; push Not at hcon
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := lt_trans (by positivity) hcon.1
      have hℓ_nn : 0 ≤ ℓ := by exact_mod_cast hℓ_pos.le
      have hnat_eq : (ℓ.toNat : ℝ) = (ℓ : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hℓ_nn]
      have hgtL : L < ℓ.toNat := (Nat.floor_lt (by positivity)).mpr (by rw [hnat_eq]; exact hcon.1)
      have hleL1 : ℓ.toNat ≤ L1 := (Nat.le_floor_iff (by positivity)).mpr (by rw [hnat_eq]; exact hcon.2)
      have hmem : ℓ ∈ Smain := by
        rw [Finset.mem_map]
        exact ⟨ℓ.toNat, Finset.mem_Ioc.mpr ⟨hgtL, hleL1⟩, Int.toNat_of_nonneg hℓ_nn⟩
      exact hℓ hmem
    have hI_tail_bd : ∀ ℓ : ℤ, ℓ ∉ Smain → ℓ ≠ 0 → ‖I ℓ‖ ≤ (C2 / M) * (1 / (ℓ : ℝ) ^ 2) := by
      intro ℓ hℓ hℓ0
      have hout := houtside ℓ hℓ
      have hibp := ibp_nonzero_outside hr4 hMpos hTpos ht.1 ht.2 hout
      have hℓne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ0
      have hden_le : (ℓ : ℝ) ^ 2 ≤ (|(ℓ : ℝ)| + T / M ^ 2) ^ 2 := by
        have h1 : |(ℓ : ℝ)| ≤ |(ℓ : ℝ)| + T / M ^ 2 := by linarith [show (0 : ℝ) < T / M ^ 2 by positivity]
        calc (ℓ : ℝ) ^ 2 = |(ℓ : ℝ)| ^ 2 := (sq_abs _).symm
          _ ≤ (|(ℓ : ℝ)| + T / M ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc ‖I ℓ‖ ≤ C2 / (M * (|(ℓ : ℝ)| + T / M ^ 2) ^ 2) := hibp
        _ ≤ C2 / (M * (ℓ : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hden_le hMpos.le)
        _ = (C2 / M) * (1 / (ℓ : ℝ) ^ 2) := by ring
    have hI0_bd : ‖I 0‖ ≤ C0 / M := by
      have hsm := phiWeight_smooth_derivs (by omega : 1 ≤ r) hMpos
      have hcd_p : ContDiff ℝ p (phiWeight r M) := hsm.1.of_le (by exact_mod_cast hpr)
      have hbd_p : ∀ j ≤ p, ∀ x ∈ Set.Icc ((4 / 5) * M) ((11 / 5) * M),
          |iteratedDeriv j (phiWeight r M) x| ≤ (10 * (r : ℝ)) ^ p / M ^ j := by
        intro j hj x _
        have h1 := hsm.2.1 j (hj.trans hpr) x
        have hr1 : (1 : ℝ) ≤ 10 * (r : ℝ) := by
          have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
          linarith
        have hpow : (10 * (r : ℝ)) ^ j ≤ (10 * (r : ℝ)) ^ p := pow_le_pow_right₀ hr1 hj
        exact h1.trans (div_le_div_of_nonneg_right hpow (by positivity))
      have hsupp_p : ∀ x, x < (4 / 5) * M ∨ (11 / 5) * M < x → phiWeight r M x = 0 := by
        intro x hx
        have hx' : x ≤ (4 / 5) * M ∨ (11 / 5) * M ≤ x := by rcases hx with h1 | h2; exact Or.inl h1.le; exact Or.inr h2.le
        simpa using hsm.2.2 0 (by omega) x hx'
      have hI0_eq : I 0 = ∫ m in ((4 / 5) * M)..((11 / 5) * M), (phiWeight r M m : ℂ) * eC (t / m) := by
        dsimp only [I]; simp
      rw [hI0_eq]
      have hiter := ibp_zero_iter p hMpos htpos (by positivity) hcd_p hbd_p hsupp_p
      have hMt : M / t ≤ M ^ (-ε) := by
        have h1 : M / t ≤ M / M ^ (1 + ε) :=
          div_le_div_of_nonneg_left hMpos.le (Real.rpow_pos_of_pos hMpos _) (hMT.trans ht.1.le)
        calc M / t ≤ M / M ^ (1 + ε) := h1
          _ = M ^ (1 : ℝ) * M ^ (-(1 + ε)) := by rw [Real.rpow_one, div_eq_mul_inv, Real.rpow_neg hMpos.le]
          _ = M ^ (-ε) := by rw [← Real.rpow_add hMpos]; ring_nf
      have hpow_M : (M / t) ^ p ≤ (M ^ 2)⁻¹ := by
        have hp_ge : 2 / ε ≤ (p : ℝ) := by
          have : (⌈2 / ε⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show ⌈2 / ε⌉₊ ≤ p by dsimp only [p]; omega)
          exact (Nat.le_ceil _).trans this
        have hεp : 2 ≤ ε * (p : ℝ) := by rwa [div_le_iff₀ hε, mul_comm] at hp_ge
        calc (M / t) ^ p ≤ (M ^ (-ε)) ^ p := pow_le_pow_left₀ (by positivity) hMt p
          _ = M ^ (-(ε * (p : ℝ))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; ring_nf
          _ ≤ M ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ M) (by linarith)
          _ = (M ^ 2)⁻¹ := by rw [Real.rpow_neg hMpos.le, Real.rpow_two]
      calc ‖∫ m in ((4 / 5) * M)..((11 / 5) * M), (phiWeight r M m : ℂ) * eC (t / m)‖
          ≤ C0 * M * (M / t) ^ p := hiter
        _ ≤ C0 * M * (M ^ 2)⁻¹ := by gcongr
        _ = C0 / M := by field_simp [hMpos.ne']
    have hI_summable : Summable I := by
      have htail_dom : Summable (fun ℓ : ℤ => if ℓ ∈ Smain ∨ ℓ = 0 then (0 : ℝ) else (C2 / M) * (1 / (ℓ : ℝ) ^ 2)) := by
        refine (tsum_inv_sq_int_le.mul_left (C2 / M)).of_nonneg_of_le (fun ℓ => by split_ifs <;> positivity) fun ℓ => ?_
        by_cases h0 : ℓ = 0
        · simp [h0]
        · by_cases hm : ℓ ∈ Smain
          · simp [hm, h0]; positivity
          · simp [hm, h0]
      have htail_norm : Summable (fun ℓ : ℤ => if ℓ ∈ Smain ∨ ℓ = 0 then (0 : ℂ) else I ℓ) := by
        refine Summable.of_norm_bounded htail_dom fun ℓ => ?_
        split_ifs with hc
        · simp
        · push Not at hc; exact hI_tail_bd ℓ hc.1 hc.2
      have hfin : Summable (fun ℓ : ℤ => if ℓ ∈ Smain ∨ ℓ = 0 then I ℓ else (0 : ℂ)) :=
        summable_of_ne_finset_zero (s := insert 0 Smain) fun ℓ hℓ => by
          simp only [Finset.mem_insert, not_or] at hℓ
          simp [hℓ.1, hℓ.2]
      have hadd := hfin.add htail_norm
      refine hadd.congr fun ℓ => ?_
      split_ifs <;> simp
    -- Apply Poisson summation `Real.tsum_eq_tsum_fourier`
    let gC : C(ℝ, ℂ) := ⟨phiIntegrand r M t, continuous_phiIntegrand (by omega : 1 ≤ r) hM⟩
    have hg_norm : ∀ K : TopologicalSpace.Compacts ℝ,
        Summable fun n : ℤ => ‖(gC.comp <| ContinuousMap.addRight n).restrict K‖ := by
      intro K
      obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
      let N : ℤ := ⌈R + (11 / 5) * M⌉ + 2
      refine summable_of_ne_finset_zero (s := Finset.Icc (-N) N) fun n hn => ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      have hzero : (gC.comp <| ContinuousMap.addRight n).restrict K = 0 := by
        ext ⟨x, hx⟩
        have hxR : |x| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
        have hx_lo : -R ≤ x := neg_le_of_abs_le hxR
        have hx_hi : x ≤ R := le_of_abs_le hxR
        have hN_ge : R + (11 / 5) * M + 2 ≤ (N : ℝ) := by
          dsimp only [N]; push_cast; linarith [Int.le_ceil (R + (11 / 5) * M)]
        change phiIntegrand r M t (x + (n : ℝ)) = 0
        refine phiIntegrand_zero_outside (by omega : 1 ≤ r) hM ?_
        rcases hn with hlt | hgt
        · left
          have : (n : ℝ) < -(N : ℝ) := by exact_mod_cast hlt
          linarith
        · right
          have : (N : ℝ) < (n : ℝ) := by exact_mod_cast hgt
          linarith
      rw [hzero, norm_zero]
    have hFf_sum : Summable (fun n : ℤ => 𝓕 (gC : ℝ → ℂ) (n : ℝ)) := by
      have heq : (fun n : ℤ => 𝓕 (gC : ℝ → ℂ) (n : ℝ)) = fun n : ℤ => I (-n) := by
        ext n; exact fourier_phiIntegrand_eq (by omega : 1 ≤ r) hM n
      rw [heq]
      exact hI_summable.comp_injective neg_injective
    have hpoisson := Real.tsum_eq_tsum_fourier hg_norm hFf_sum 0
    have hLHS_p : ∑' n : ℤ, gC (0 + (n : ℝ)) = phiSum r M t :=
      tsum_phiIntegrand_eq_phiSum (by omega : 1 ≤ r) hM
    have hRHS_p : ∑' n : ℤ, 𝓕 (gC : ℝ → ℂ) (n : ℝ) * fourier n (0 : UnitAddCircle) = ∑' ℓ : ℤ, I ℓ := by
      have h1 : (fun n : ℤ => 𝓕 (gC : ℝ → ℂ) (n : ℝ) * fourier n (0 : UnitAddCircle)) = fun n => I (-n) := by
        ext n
        have hf0 : fourier n (0 : UnitAddCircle) = 1 := by simp [fourier_apply]
        rw [hf0, mul_one]
        exact fourier_phiIntegrand_eq (by omega : 1 ≤ r) hM n
      rw [h1]
      exact (Equiv.neg ℤ).tsum_eq I
    have hphi_eq : phiSum r M t = ∑' ℓ : ℤ, I ℓ := by
      rw [← hLHS_p, ← hRHS_p]; exact hpoisson
    -- Match main terms `∑ ℓ ∈ Ioc L L1`
    have hmain_eq : ((Real.sqrt (M ^ 3 / T) : ℝ) : ℂ) *
        ∑ ℓ ∈ Finset.Ioc L L1, b t ℓ * eC (2 * Real.sqrt ((ℓ : ℝ) * t)) =
        ∑ ℓ ∈ Smain, I ℓ := by
      rw [Finset.mul_sum, Finset.sum_map]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
        have : 0 < ℓ := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hℓ).1
        exact_mod_cast this
      dsimp only [b, I, b1Fun, Function.Embedding.coeFn_mk]
      have hcancel : ((Real.sqrt (M ^ 3 / T) : ℝ) : ℂ) * (((Real.sqrt (M ^ 3 / T))⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsq_pos.ne', Complex.ofReal_one]
      calc ((Real.sqrt (M ^ 3 / T) : ℝ) : ℂ) *
            ((((Real.sqrt (M ^ 3 / T))⁻¹ : ℝ) : ℂ) *
              (∫ m in ((4 / 5) * M)..((11 / 5) * M), (phiWeight r M m : ℂ) * eC (omPhase (ℓ : ℝ) t m ^ 2)) *
              eC (2 * Real.sqrt ((ℓ : ℝ) * t)))
          = eC (2 * Real.sqrt ((ℓ : ℝ) * t)) *
              ∫ m in ((4 / 5) * M)..((11 / 5) * M), (phiWeight r M m : ℂ) * eC (omPhase (ℓ : ℝ) t m ^ 2) := by
            rw [← mul_assoc, ← mul_assoc, hcancel, one_mul, mul_comm]
        _ = ∫ m in ((4 / 5) * M)..((11 / 5) * M),
              eC (2 * Real.sqrt ((ℓ : ℝ) * t)) * ((phiWeight r M m : ℂ) * eC (omPhase (ℓ : ℝ) t m ^ 2)) := by
            rw [← intervalIntegral.integral_const_mul]
        _ = ∫ m in ((4 / 5) * M)..((11 / 5) * M), (phiWeight r M m : ℂ) * eC (t / m + ((ℓ : ℤ) : ℝ) * m) := by
            refine intervalIntegral.integral_congr fun m hm => ?_
            rw [Set.uIcc_of_le (by linarith : (4 / 5) * M ≤ (11 / 5) * M)] at hm
            have hmpos : 0 < m := by linarith [hm.1]
            have hsq : 2 * Real.sqrt ((ℓ : ℝ) * t) + omPhase (ℓ : ℝ) t m ^ 2 = t / m + (ℓ : ℝ) * m := by
              unfold omPhase
              have hprod : Real.sqrt (t / m) * Real.sqrt ((ℓ : ℝ) * m) = Real.sqrt ((ℓ : ℝ) * t) := by
                rw [← Real.sqrt_mul (by positivity), show t / m * ((ℓ : ℝ) * m) = (ℓ : ℝ) * t by
                  field_simp [hmpos.ne']]
              have hs1 : Real.sqrt (t / m) ^ 2 = t / m := Real.sq_sqrt (by positivity)
              have hs2 : Real.sqrt ((ℓ : ℝ) * m) ^ 2 = (ℓ : ℝ) * m := Real.sq_sqrt (by positivity)
              nlinarith
            push_cast
            rw [← hsq, eC_add]; ring
    -- Bound the tail `∑' ℓ : ℤ, if ℓ ∈ Smain then 0 else I ℓ`
    have hsplit_tsum : (∑' ℓ : ℤ, I ℓ) - ∑ ℓ ∈ Smain, I ℓ =
        ∑' ℓ : ℤ, if ℓ ∈ Smain then (0 : ℂ) else I ℓ := by
      have hfin : Summable (fun ℓ : ℤ => if ℓ ∈ Smain then I ℓ else (0 : ℂ)) :=
        summable_of_ne_finset_zero (s := Smain) fun ℓ hℓ => by simp [hℓ]
      have htail : Summable (fun ℓ : ℤ => if ℓ ∈ Smain then (0 : ℂ) else I ℓ) := by
        have := hI_summable.sub hfin
        refine this.congr fun ℓ => by split_ifs <;> simp
      have hsum_main : ∑' ℓ : ℤ, (if ℓ ∈ Smain then I ℓ else (0 : ℂ)) = ∑ ℓ ∈ Smain, I ℓ := by
        rw [tsum_eq_sum (s := Smain) fun ℓ hℓ => by simp [hℓ]]
        exact Finset.sum_congr rfl fun ℓ hℓ => by simp [hℓ]
      rw [← hsum_main, ← hI_summable.tsum_sub hfin]
      refine tsum_congr fun ℓ => by split_ifs <;> simp
    have htail_norm_le : ‖∑' ℓ : ℤ, if ℓ ∈ Smain then (0 : ℂ) else I ℓ‖ ≤ (C0 + C2 * S2) / M := by
      have h0_sum : Summable (fun ℓ : ℤ => if ℓ = 0 then C0 / M else (0 : ℝ)) :=
        summable_of_ne_finset_zero (s := {0}) fun ℓ hℓ => by
          have hne : ℓ ≠ 0 := by simpa using hℓ
          simp [hne]
      have h1_sum : Summable (fun ℓ : ℤ => if ℓ = 0 then (0 : ℝ) else (C2 / M) * (1 / (ℓ : ℝ) ^ 2)) := by
        refine (tsum_inv_sq_int_le.mul_left (C2 / M)).congr fun ℓ => by split_ifs <;> simp
      have hdom : Summable (fun ℓ : ℤ => if ℓ = 0 then C0 / M else (C2 / M) * (1 / (ℓ : ℝ) ^ 2)) :=
        (h0_sum.add h1_sum).congr fun ℓ => by split_ifs <;> simp
      have hpt : ∀ ℓ : ℤ, ‖if ℓ ∈ Smain then (0 : ℂ) else I ℓ‖ ≤
          if ℓ = 0 then C0 / M else (C2 / M) * (1 / (ℓ : ℝ) ^ 2) := by
        intro ℓ
        by_cases hm : ℓ ∈ Smain
        · simp only [hm, ↓reduceIte, norm_zero]; split_ifs <;> positivity
        · simp only [hm, ↓reduceIte]
          by_cases h0 : ℓ = 0
          · subst h0; simp only [↓reduceIte]; exact hI0_bd
          · simp only [h0, ↓reduceIte]; exact hI_tail_bd ℓ hm h0
      have hnorm_sum : Summable (fun ℓ : ℤ => ‖if ℓ ∈ Smain then (0 : ℂ) else I ℓ‖) :=
        hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
      have htsum_dom : ∑' ℓ : ℤ, (if ℓ = 0 then C0 / M else (C2 / M) * (1 / (ℓ : ℝ) ^ 2)) =
          (C0 + C2 * S2) / M := by
        have heq : (fun ℓ : ℤ => if ℓ = 0 then C0 / M else (C2 / M) * (1 / (ℓ : ℝ) ^ 2)) =
            fun ℓ : ℤ => (if ℓ = 0 then C0 / M else (0 : ℝ)) +
              (if ℓ = 0 then (0 : ℝ) else (C2 / M) * (1 / (ℓ : ℝ) ^ 2)) := by
          ext ℓ; split_ifs <;> simp
        rw [heq, h0_sum.tsum_add h1_sum]
        have hs0 : ∑' ℓ : ℤ, (if ℓ = 0 then C0 / M else (0 : ℝ)) = C0 / M := by
          rw [tsum_eq_single (0 : ℤ) fun ℓ hℓ => by simp [hℓ]]; simp
        have hs1 : ∑' ℓ : ℤ, (if ℓ = 0 then (0 : ℝ) else (C2 / M) * (1 / (ℓ : ℝ) ^ 2)) = (C2 / M) * S2 := by
          dsimp only [S2]; rw [← tsum_mul_left]
          refine tsum_congr fun ℓ => by split_ifs <;> ring
        rw [hs0, hs1]; ring
      calc ‖∑' ℓ : ℤ, if ℓ ∈ Smain then (0 : ℂ) else I ℓ‖
          ≤ ∑' ℓ : ℤ, ‖if ℓ ∈ Smain then (0 : ℂ) else I ℓ‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' ℓ : ℤ, (if ℓ = 0 then C0 / M else (C2 / M) * (1 / (ℓ : ℝ) ^ 2)) :=
            hnorm_sum.tsum_le_tsum hpt hdom
        _ = (C0 + C2 * S2) / M := htsum_dom
    rw [hphi_eq, hmain_eq, hsplit_tsum]
    have hCle : C0 + C2 * S2 ≤ C := by dsimp only [C]; linarith [le_max_left (C0 + C2 * S2) Cstat]
    exact htail_norm_le.trans (div_le_div_of_nonneg_right hCle hMpos.le)

theorem lemma3_trivial_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M T t : ℝ), 2 ≤ M → M ^ (1 + ε) ≤ T → T < t → t ≤ 2 * T →
        ‖phiSum (phiOrder ε) M t‖ ≤ C * (Real.sqrt (T / M) + 1 / M) := by
  obtain ⟨C, hCpos, hP⟩ := lemma3_poisson_b ε hε
  refine ⟨5 * C, by positivity, fun M T t hM hMT ht1 ht2 => ?_⟩
  obtain ⟨b, hb_bd, _, happrox⟩ := hP M T hM hMT
  have hMpos : 0 < M := by linarith
  have hTpos : 0 < T := lt_of_lt_of_le (Real.rpow_pos_of_pos hMpos _) hMT
  set L : ℕ := ⌊T / (5 * M ^ 2)⌋₊
  set L1 : ℕ := ⌊5 * T / M ^ 2⌋₊
  set S : ℂ := ((Real.sqrt (M ^ 3 / T) : ℝ) : ℂ) *
    ∑ ℓ ∈ Finset.Ioc L L1, b t ℓ * eC (2 * Real.sqrt ((ℓ : ℝ) * t))
  have herr := happrox t ⟨ht1, ht2⟩
  have hS_bd : ‖S‖ ≤ 5 * C * Real.sqrt (T / M) := by
    dsimp only [S]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsum_bd : ‖∑ ℓ ∈ Finset.Ioc L L1, b t ℓ * eC (2 * Real.sqrt ((ℓ : ℝ) * t))‖ ≤
        C * (5 * T / M ^ 2) := by
      calc _ ≤ ∑ ℓ ∈ Finset.Ioc L L1, ‖b t ℓ * eC (2 * Real.sqrt ((ℓ : ℝ) * t))‖ := norm_sum_le _ _
        _ ≤ ∑ _ℓ ∈ Finset.Ioc L L1, C := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            rw [norm_mul, norm_eC, mul_one]
            exact hb_bd t ⟨ht1, ht2⟩ ℓ hℓ
        _ = ((L1 - L : ℕ) : ℝ) * C := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ (L1 : ℝ) * C := by gcongr; exact_mod_cast Nat.sub_le L1 L
        _ ≤ (5 * T / M ^ 2) * C := by gcongr; exact Nat.floor_le (by positivity)
        _ = C * (5 * T / M ^ 2) := mul_comm _ _
    have hsq_eq : Real.sqrt (M ^ 3 / T) * (T / M ^ 2) = Real.sqrt (T / M) := by
      have h1 : (T / M ^ 2) = Real.sqrt ((T / M ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      rw [h1, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hMpos.ne', hTpos.ne']
    calc Real.sqrt (M ^ 3 / T) * ‖∑ ℓ ∈ Finset.Ioc L L1, b t ℓ * eC (2 * Real.sqrt ((ℓ : ℝ) * t))‖
        ≤ Real.sqrt (M ^ 3 / T) * (C * (5 * T / M ^ 2)) := by gcongr
      _ = 5 * C * (Real.sqrt (M ^ 3 / T) * (T / M ^ 2)) := by ring
      _ = 5 * C * Real.sqrt (T / M) := by rw [hsq_eq]
  have htri : ‖phiSum (phiOrder ε) M t‖ ≤ ‖phiSum (phiOrder ε) M t - S‖ + ‖S‖ := by
    have := norm_add_le (phiSum (phiOrder ε) M t - S) S
    simpa [sub_add_cancel] using this
  calc ‖phiSum (phiOrder ε) M t‖ ≤ C / M + 5 * C * Real.sqrt (T / M) := by linarith
    _ ≤ 5 * C * (Real.sqrt (T / M) + 1 / M) := by
        have : 0 ≤ C / M := by positivity
        rw [show 5 * C * (Real.sqrt (T / M) + 1 / M) = 5 * C * Real.sqrt (T / M) + 5 * (C / M) by ring]
        linarith

end

end IwaniecLaborde
