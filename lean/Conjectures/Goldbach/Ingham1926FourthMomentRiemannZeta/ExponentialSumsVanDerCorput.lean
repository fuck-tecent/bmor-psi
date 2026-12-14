import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsSummationPoisson
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/- Adapted from AnalyticNumberTheory.ExponentialSums.VanDerCorput, lixiang90 and contributors, Apache 2.0. -/
noncomputable section

open Complex Finset MeasureTheory Set
open scoped BigOperators Topology
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.ExponentialSums

section KusminLandau

end KusminLandau

section DerivativeTests

end DerivativeTests

section OscillatoryIntegrals

private lemma vanDerCorput_integral_first_deriv_mono_pos {F F' F'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {m : ℝ} (hm : 0 < m)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hF''_cont : ContinuousOn F'' (Set.Icc a b))
    (hmono : (∀ t ∈ Set.Icc a b, 0 ≤ F'' t) ∨ (∀ t ∈ Set.Icc a b, F'' t ≤ 0))
    (hpos : ∀ t ∈ Set.Icc a b, m ≤ F' t) :
    ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ ≤ 4 / m := by
  have hF'_ne : ∀ t ∈ Set.Icc a b, (F' t : ℂ) ≠ 0 := fun t ht =>
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hm (hpos t ht)).ne'
  have hF'_cont : ContinuousOn F' (Set.Icc a b) := fun t ht =>
    (hF' t ht).continuousAt.continuousWithinAt
  let u : ℝ → ℂ := fun t => (Complex.I * (F' t : ℂ))⁻¹
  let u' : ℝ → ℂ := fun t => -(Complex.I * (F'' t : ℂ)) / (Complex.I * (F' t : ℂ)) ^ 2
  let v : ℝ → ℂ := fun t => Complex.exp ((F t : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun t => Complex.I * (F' t : ℂ) * Complex.exp ((F t : ℂ) * Complex.I)
  have hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    have h1 : HasDerivAt (fun x => Complex.I * (F' x : ℂ)) (Complex.I * (F'' t : ℂ)) t :=
      (hF' t ht).ofReal_comp.const_mul Complex.I
    have hne : Complex.I * (F' t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (hF'_ne t ht)
    exact h1.inv hne
  have hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    have h1 : HasDerivAt (fun x => (F x : ℂ) * Complex.I) ((F' t : ℂ) * Complex.I) t :=
      (hF t ht).ofReal_comp.mul_const Complex.I
    convert h1.cexp using 1
    dsimp only [v']; ring
  have hu' : IntervalIntegrable u' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hnum : ContinuousOn (fun t => -(Complex.I * (F'' t : ℂ))) (Set.Icc a b) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF''_cont)).neg
    have hden : ContinuousOn (fun t => (Complex.I * (F' t : ℂ)) ^ 2) (Set.Icc a b) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF'_cont)).pow 2
    exact (hnum.div hden fun t ht =>
      pow_ne_zero 2 (mul_ne_zero Complex.I_ne_zero (hF'_ne t ht))).integrableOn_Icc
  have hv' : IntervalIntegrable v' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine ContinuousOn.integrableOn_Icc ?_
    have hFc : ContinuousOn F (Set.Icc a b) := fun t ht =>
      (hF t ht).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF'_cont)).mul
      (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hFc).mul
        continuousOn_const))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs : ∫ t in a..b, u t * v' t = ∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    have hne : Complex.I * (F' t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (hF'_ne t ht)
    dsimp only [u, v']
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hlhs] at hibp
  rw [hibp]
  have hbd_end : ‖u b * v b - u a * v a‖ ≤ 2 / m := by
    have hua : ‖u a * v a‖ ≤ 1 / m := by
      have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
      rw [norm_mul, show v a = Complex.exp ((F a : ℝ) * Complex.I) from rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hm (hpos a ha_mem)),
        one_div]
      exact inv_anti₀ hm (hpos a ha_mem)
    have hub : ‖u b * v b‖ ≤ 1 / m := by
      have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
      rw [norm_mul, show v b = Complex.exp ((F b : ℝ) * Complex.I) from rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hm (hpos b hb_mem)),
        one_div]
      exact inv_anti₀ hm (hpos b hb_mem)
    calc ‖u b * v b - u a * v a‖ ≤ ‖u b * v b‖ + ‖u a * v a‖ := norm_sub_le _ _
      _ ≤ 1 / m + 1 / m := add_le_add hub hua
      _ = 2 / m := by ring
  have hnorm_int : ‖∫ t in a..b, u' t * v t‖ ≤ 2 / m := by
    have hnorm_le : ‖∫ t in a..b, u' t * v t‖ ≤ ∫ t in a..b, ‖u' t * v t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hfun_eq : ∀ t ∈ Set.uIcc a b, ‖u' t * v t‖ = |F'' t| / F' t ^ 2 := fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      rw [norm_mul, show v t = Complex.exp ((F t : ℝ) * Complex.I) from rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      dsimp only [u']
      rw [norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have hcongr : ∫ t in a..b, ‖u' t * v t‖ = ∫ t in a..b, |F'' t| / F' t ^ 2 :=
      intervalIntegral.integral_congr hfun_eq
    have hcalc : ∫ t in a..b, |F'' t| / F' t ^ 2 ≤ 2 / m := by
      have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
      have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
      rcases hmono with hnonneg | hnonpos
      · have hEq : ∀ t ∈ Set.uIcc a b, |F'' t| / F' t ^ 2 = F'' t / F' t ^ 2 := fun t ht => by
          rw [Set.uIcc_of_le hab] at ht
          rw [abs_of_nonneg (hnonneg t ht)]
        rw [intervalIntegral.integral_congr hEq]
        have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => -(F' x)⁻¹) (F'' t / F' t ^ 2) t :=
          fun t ht => by
            rw [Set.uIcc_of_le hab] at ht
            have hne : F' t ≠ 0 := (lt_of_lt_of_le hm (hpos t ht)).ne'
            convert ((hF' t ht).inv hne).neg using 1
            simp [div_eq_mul_inv]
        have hint : IntervalIntegrable (fun t => F'' t / F' t ^ 2) volume a b := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
          exact (hF''_cont.div (hF'_cont.pow 2) fun t ht =>
            pow_ne_zero 2 (lt_of_lt_of_le hm (hpos t ht)).ne').integrableOn_Icc
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have h1 : (F' a)⁻¹ ≤ 1 / m := one_div m ▸ inv_anti₀ hm (hpos a ha_mem)
        have h2 : 0 ≤ (F' b)⁻¹ := inv_nonneg.mpr (hm.le.trans (hpos b hb_mem))
        have h12 : 1 / m ≤ 2 / m := by
          rw [div_le_div_iff_of_pos_right hm]; norm_num
        linarith
      · have hEq : ∀ t ∈ Set.uIcc a b, |F'' t| / F' t ^ 2 = -(F'' t / F' t ^ 2) := fun t ht => by
          rw [Set.uIcc_of_le hab] at ht
          rw [abs_of_nonpos (hnonpos t ht), neg_div]
        rw [intervalIntegral.integral_congr hEq]
        have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => (F' x)⁻¹) (-(F'' t / F' t ^ 2)) t :=
          fun t ht => by
            rw [Set.uIcc_of_le hab] at ht
            have hne : F' t ≠ 0 := (lt_of_lt_of_le hm (hpos t ht)).ne'
            convert (hF' t ht).inv hne using 1
            simp [div_eq_mul_inv]
        have hint : IntervalIntegrable (fun t => -(F'' t / F' t ^ 2)) volume a b := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
          exact (hF''_cont.div (hF'_cont.pow 2) fun t ht =>
            pow_ne_zero 2 (lt_of_lt_of_le hm (hpos t ht)).ne').neg.integrableOn_Icc
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have h1 : (F' b)⁻¹ ≤ 1 / m := one_div m ▸ inv_anti₀ hm (hpos b hb_mem)
        have h2 : 0 ≤ (F' a)⁻¹ := inv_nonneg.mpr (hm.le.trans (hpos a ha_mem))
        have h12 : 1 / m ≤ 2 / m := by
          rw [div_le_div_iff_of_pos_right hm]; norm_num
        linarith
    exact hnorm_le.trans (hcongr ▸ hcalc)
  calc ‖u b * v b - u a * v a - ∫ t in a..b, u' t * v t‖
      ≤ ‖u b * v b - u a * v a‖ + ‖∫ t in a..b, u' t * v t‖ := norm_sub_le _ _
    _ ≤ 2 / m + 2 / m := add_le_add hbd_end hnorm_int
    _ = 4 / m := by ring

theorem vanDerCorput_integral_first_deriv {F F' F'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {m : ℝ} (hm : 0 < m)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hF''_cont : ContinuousOn F'' (Set.Icc a b))
    (hmono : (∀ t ∈ Set.Icc a b, 0 ≤ F'' t) ∨ (∀ t ∈ Set.Icc a b, F'' t ≤ 0))
    (hbd : ∀ t ∈ Set.Icc a b, m ≤ |F' t|) :
    ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ ≤ 4 / m := by
  have hF'_cont : ContinuousOn F' (Set.Icc a b) := fun t ht =>
    (hF' t ht).continuousAt.continuousWithinAt
  have hne0 : ∀ t ∈ Set.Icc a b, F' t ≠ 0 := fun t ht =>
    abs_pos.mp (lt_of_lt_of_le hm (hbd t ht))
  by_cases ha_pos : 0 < F' a
  · refine vanDerCorput_integral_first_deriv_mono_pos hab hm hF hF' hF''_cont hmono fun t ht => ?_
    have ht_pos : 0 < F' t := by
      by_contra hle
      have hlt0 : F' t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne0 t ht)
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 (hF'_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨hlt0.le, ha_pos.le⟩
      exact hne0 c ⟨hc.1, hc.2.trans ht.2⟩ hc0
    simpa [abs_of_pos ht_pos] using hbd t ht
  · have ha_neg : F' a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) (hne0 a (Set.left_mem_Icc.mpr hab))
    let GF : ℝ → ℝ := fun t => -F t
    let GF' : ℝ → ℝ := fun t => -F' t
    let GF'' : ℝ → ℝ := fun t => -F'' t
    have hconj :
        ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ =
          ‖∫ t in a..b, Complex.exp ((GF t : ℂ) * Complex.I)‖ := by
      have h1 : ∫ t in a..b, Complex.exp ((GF t : ℂ) * Complex.I) =
          starRingEnd ℂ (∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)) := by
        rw [← intervalIntegral.intervalIntegral_conj]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [← Complex.exp_conj]
        simp [GF, Complex.conj_ofReal]
      rw [h1, Complex.norm_conj]
    rw [hconj]
    have hGF : ∀ t ∈ Set.Icc a b, HasDerivAt GF (GF' t) t := fun t ht => (hF t ht).neg
    have hGF' : ∀ t ∈ Set.Icc a b, HasDerivAt GF' (GF'' t) t := fun t ht => (hF' t ht).neg
    have hmono' : (∀ t ∈ Set.Icc a b, 0 ≤ GF'' t) ∨ (∀ t ∈ Set.Icc a b, GF'' t ≤ 0) :=
      hmono.symm.imp (fun h t ht => neg_nonneg.mpr (h t ht)) (fun h t ht => neg_nonpos.mpr (h t ht))
    refine vanDerCorput_integral_first_deriv_mono_pos hab hm hGF hGF' hF''_cont.neg hmono' fun t ht => ?_
    have ht_neg : F' t < 0 := by
      by_contra hle
      have hgt0 : 0 < F' t := lt_of_le_of_ne (not_lt.mp hle) (hne0 t ht).symm
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc ht.1 (hF'_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨ha_neg.le, hgt0.le⟩
      exact hne0 c ⟨hc.1, hc.2.trans ht.2⟩ hc0
    simpa [GF', abs_of_neg ht_neg] using hbd t ht

theorem vanDerCorput_integral_second_deriv {F F' F'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {r : ℝ} (hr : 0 < r)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hF''_cont : ContinuousOn F'' (Set.Icc a b))
    (hbd : ∀ t ∈ Set.Icc a b, r ≤ |F'' t|) :
    ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ ≤ 8 / Real.sqrt r := by
  have hne0 : ∀ t ∈ Set.Icc a b, F'' t ≠ 0 := fun t ht =>
    abs_pos.mp (lt_of_lt_of_le hr (hbd t ht))
  have hsign : (∀ t ∈ Set.Icc a b, r ≤ F'' t) ∨ (∀ t ∈ Set.Icc a b, F'' t ≤ -r) := by
    by_cases ha_pos : 0 < F'' a
    · left
      intro t ht
      have ht_pos : 0 < F'' t := by
        by_contra hle
        have hlt0 : F'' t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne0 t ht)
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 (hF''_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨hlt0.le, ha_pos.le⟩
        exact hne0 c ⟨hc.1, hc.2.trans ht.2⟩ hc0
      simpa [abs_of_pos ht_pos] using hbd t ht
    · right
      intro t ht
      have ha_neg : F'' a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) (hne0 a (Set.left_mem_Icc.mpr hab))
      have ht_neg : F'' t < 0 := by
        by_contra hle
        have hgt0 : 0 < F'' t := lt_of_le_of_ne (not_lt.mp hle) (hne0 t ht).symm
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc ht.1 (hF''_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨ha_neg.le, hgt0.le⟩
        exact hne0 c ⟨hc.1, hc.2.trans ht.2⟩ hc0
      have h := hbd t ht
      rw [abs_of_neg ht_neg] at h
      linarith
  have hF_int : IntervalIntegrable (fun t => Complex.exp ((F t : ℂ) * Complex.I)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hFc : ContinuousOn F (Set.Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
    exact (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hFc).mul continuousOn_const)).integrableOn_Icc
  let δ : ℝ := 2 / Real.sqrt r
  have hδ : 0 < δ := by positivity
  have hδ_val : 2 * δ + 8 / (r * δ) = 8 / Real.sqrt r := by
    dsimp only [δ]
    have hs : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    field_simp [(Real.sqrt_pos.mpr hr).ne']
    nlinarith [hs]
  suffices hpos_case : ∀ {G G' G'' : ℝ → ℝ},
      (∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t) →
      (∀ t ∈ Set.Icc a b, HasDerivAt G' (G'' t) t) →
      ContinuousOn G'' (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, r ≤ G'' t) →
      ‖∫ t in a..b, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 8 / Real.sqrt r by
    rcases hsign with hp | hn
    · exact hpos_case hF hF' hF''_cont hp
    · let GF : ℝ → ℝ := fun t => -F t
      let GF' : ℝ → ℝ := fun t => -F' t
      let GF'' : ℝ → ℝ := fun t => -F'' t
      have hconj :
          ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ =
            ‖∫ t in a..b, Complex.exp ((GF t : ℂ) * Complex.I)‖ := by
        have h1 : ∫ t in a..b, Complex.exp ((GF t : ℂ) * Complex.I) =
            starRingEnd ℂ (∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)) := by
          rw [← intervalIntegral.intervalIntegral_conj]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [← Complex.exp_conj]
          simp [GF, Complex.conj_ofReal]
        rw [h1, Complex.norm_conj]
      rw [hconj]
      have hGF : ∀ t ∈ Set.Icc a b, HasDerivAt GF (GF' t) t := fun t ht => (hF t ht).neg
      have hGF' : ∀ t ∈ Set.Icc a b, HasDerivAt GF' (GF'' t) t := fun t ht => (hF' t ht).neg
      exact hpos_case hGF hGF' hF''_cont.neg (fun t ht => by dsimp only [GF'']; linarith [hn t ht])
  intro G G' G'' hG hG' hG''_cont hG''_lb
  have hG'_cont : ContinuousOn G' (Set.Icc a b) := fun t ht =>
    (hG' t ht).continuousAt.continuousWithinAt
  have hG'_mvt : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b → r * (y - x) ≤ G' y - G' x := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    have hcont : ContinuousOn G' (Set.Icc x y) := hG'_cont.mono (Set.Icc_subset_Icc hx hy)
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope G' G'' hlt hcont
      (fun t ht => hG' t ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩)
    have hlb : r ≤ (G' y - G' x) / (y - x) := hEq ▸ hG''_lb ξ ⟨hx.trans hξ.1.le, hξ.2.le.trans hy⟩
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hlb
  have hG_int : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable (fun t => Complex.exp ((G t : ℂ) * Complex.I)) volume u v := by
    intro u v hu huv hv
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    have hGc : ContinuousOn G (Set.Icc u v) := fun t ht =>
      (hG t ⟨hu.trans ht.1, ht.2.trans hv⟩).continuousAt.continuousWithinAt
    exact (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hGc).mul continuousOn_const)).integrableOn_Icc
  have htriv_int : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      ‖∫ t in u..v, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ v - u := by
    intro u v hu huv hv
    calc ‖∫ t in u..v, Complex.exp ((G t : ℂ) * Complex.I)‖
        ≤ ∫ t in u..v, ‖Complex.exp ((G t : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm huv
      _ = ∫ _t in u..v, (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [show (G t : ℂ) * Complex.I = ((G t : ℝ) : ℂ) * Complex.I from rfl,
            Complex.norm_exp_ofReal_mul_I]
      _ = v - u := by simp
  have houter_int : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      (∀ t ∈ Set.Icc u v, r * δ ≤ |G' t|) →
      ‖∫ t in u..v, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 4 / (r * δ) := by
    intro u v hu huv hv hbd'
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu hv
    exact vanDerCorput_integral_first_deriv huv (mul_pos hr hδ) (fun t ht => hG t (hsub ht))
      (fun t ht => hG' t (hsub ht)) (hG''_cont.mono hsub)
      (Or.inl fun t ht => hr.le.trans (hG''_lb t (hsub ht))) hbd'
  by_cases hpos_a : 0 ≤ G' a
  · let u := min b (a + δ)
    have hau : a ≤ u := le_min hab (by linarith)
    have hub : u ≤ b := min_le_left _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hG_int le_rfl hau hub)
      (hG_int hau hub le_rfl)
    rw [← hsplit]
    have h1 : ‖∫ t in a..u, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ δ :=
      (htriv_int le_rfl hau hub).trans (by linarith [min_le_right b (a + δ)])
    have h2 : ‖∫ t in u..b, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 4 / (r * δ) := by
      rcases eq_or_lt_of_le hub with heq | hlt
      · simp [heq]; positivity
      · have hua : u = a + δ := by
          have : a + δ ≤ b := by
            by_contra hcon
            have : u = b := min_eq_left (not_le.mp hcon).le
            linarith
          exact min_eq_right this
        refine houter_int hau hub le_rfl fun t ht => ?_
        have hlb : r * δ ≤ G' t := by
          have hmvt := hG'_mvt le_rfl (by linarith [ht.1, hua]) ht.2
          nlinarith [ht.1, hua]
        exact hlb.trans (le_abs_self _)
    calc ‖(∫ t in a..u, _) + (∫ t in u..b, _)‖ ≤ ‖∫ t in a..u, _‖ + ‖∫ t in u..b, _‖ :=
          norm_add_le _ _
      _ ≤ δ + 4 / (r * δ) := add_le_add h1 h2
      _ ≤ 2 * δ + 8 / (r * δ) := by
          have h8 : 8 / (r * δ) = 2 * (4 / (r * δ)) := by ring
          nlinarith [hδ, show (0 : ℝ) ≤ 4 / (r * δ) by positivity]
      _ = 8 / Real.sqrt r := hδ_val
  · by_cases hneg_b : G' b ≤ 0
    · let u := max a (b - δ)
      have hau : a ≤ u := le_max_left _ _
      have hub : u ≤ b := max_le hab (by linarith)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hG_int le_rfl hau hub)
        (hG_int hau hub le_rfl)
      rw [← hsplit]
      have h2 : ‖∫ t in u..b, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ δ :=
        (htriv_int hau hub le_rfl).trans (by linarith [le_max_right a (b - δ)])
      have h1 : ‖∫ t in a..u, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 4 / (r * δ) := by
        rcases eq_or_lt_of_le hau with heq | hlt
        · simp [← heq]; positivity
        · have hub' : u = b - δ := by
            have : a ≤ b - δ := by
              by_contra hcon
              have : u = a := max_eq_left (not_le.mp hcon).le
              linarith
            exact max_eq_right this
          refine houter_int le_rfl hau hub fun t ht => ?_
          have hub_t : G' t ≤ -(r * δ) := by
            have hmvt := hG'_mvt ht.1 (by linarith [ht.2, hub']) le_rfl
            nlinarith [ht.2, hub']
          exact (by linarith : r * δ ≤ -G' t).trans (neg_le_abs _)
      calc ‖(∫ t in a..u, _) + (∫ t in u..b, _)‖ ≤ ‖∫ t in a..u, _‖ + ‖∫ t in u..b, _‖ :=
            norm_add_le _ _
        _ ≤ 4 / (r * δ) + δ := add_le_add h1 h2
        _ ≤ 2 * δ + 8 / (r * δ) := by
          have h8 : 8 / (r * δ) = 2 * (4 / (r * δ)) := by ring
          nlinarith [hδ, show (0 : ℝ) ≤ 4 / (r * δ) by positivity]
        _ = 8 / Real.sqrt r := hδ_val
    · have ha_neg : G' a < 0 := not_le.mp hpos_a
      have hb_pos : 0 < G' b := not_le.mp hneg_b
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab hG'_cont ⟨ha_neg.le, hb_pos.le⟩
      let u := max a (c - δ)
      let v := min b (c + δ)
      have hau : a ≤ u := le_max_left _ _
      have huc : u ≤ c := max_le hc.1 (by linarith)
      have hcv : c ≤ v := le_min hc.2 (by linarith)
      have hvb : v ≤ b := min_le_left _ _
      have huv : u ≤ v := huc.trans hcv
      have hsplit_all :
          ∫ t in a..b, Complex.exp ((G t : ℂ) * Complex.I) =
            (∫ t in a..u, Complex.exp ((G t : ℂ) * Complex.I)) +
              (∫ t in u..v, Complex.exp ((G t : ℂ) * Complex.I)) +
              (∫ t in v..b, Complex.exp ((G t : ℂ) * Complex.I)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hG_int le_rfl (hau.trans huv) hvb)
          (hG_int (hau.trans huv) hvb le_rfl)]
        congr 1
        exact (intervalIntegral.integral_add_adjacent_intervals (hG_int le_rfl hau (huv.trans hvb))
          (hG_int hau huv hvb)).symm
      rw [hsplit_all]
      have h1 : ‖∫ t in a..u, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 4 / (r * δ) := by
        rcases eq_or_lt_of_le hau with heq | _
        · simp [← heq]; positivity
        · have hu_eq : u = c - δ := max_eq_right (by
            by_contra hcon
            have : u = a := max_eq_left (not_le.mp hcon).le
            linarith)
          refine houter_int le_rfl hau (huc.trans hc.2) fun t ht => ?_
          have hmvt := hG'_mvt ht.1 (ht.2.trans huc) hc.2
          have hle_neg : G' t ≤ -(r * δ) := by nlinarith [ht.2, hu_eq, hc0, hr]
          exact (by linarith : r * δ ≤ -G' t).trans (neg_le_abs _)
      have h2 : ‖∫ t in u..v, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 2 * δ :=
        (htriv_int hau huv hvb).trans (by linarith [le_max_right a (c - δ), min_le_right b (c + δ)])
      have h3 : ‖∫ t in v..b, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 4 / (r * δ) := by
        rcases eq_or_lt_of_le hvb with heq | _
        · simp [heq]; positivity
        · have hv_eq : v = c + δ := min_eq_right (by
            by_contra hcon
            have : v = b := min_eq_left (not_le.mp hcon).le
            linarith)
          refine houter_int (hc.1.trans hcv) hvb le_rfl fun t ht => ?_
          have hmvt := hG'_mvt hc.1 (hcv.trans ht.1) ht.2
          have hge_pos : r * δ ≤ G' t := by nlinarith [ht.1, hv_eq, hc0, hr]
          exact hge_pos.trans (le_abs_self _)
      calc ‖(∫ t in a..u, _) + (∫ t in u..v, _) + (∫ t in v..b, _)‖
          ≤ ‖(∫ t in a..u, _) + (∫ t in u..v, _)‖ + ‖∫ t in v..b, _‖ := norm_add_le _ _
        _ ≤ (‖∫ t in a..u, _‖ + ‖∫ t in u..v, _‖) + ‖∫ t in v..b, _‖ :=
            by exact add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 4 / (r * δ) + 2 * δ + 4 / (r * δ) := by linarith
        _ = 2 * δ + 8 / (r * δ) := by ring
        _ = 8 / Real.sqrt r := hδ_val

end OscillatoryIntegrals

section ProcessAAndProcessB

end ProcessAAndProcessB

section ProcessBPoissonAndStationaryPhase

end ProcessBPoissonAndStationaryPhase

section ExponentPairs

structure ExponentPair where
   
  k : ℝ
   
  l : ℝ
   
  hk0 : 0 ≤ k
   
  hk_half : k ≤ 1 / 2
   
  hl_half : 1 / 2 ≤ l
   
  hl1 : l ≤ 1

def exponentPair_zero_one : ExponentPair where
  k := 0
  l := 1
  hk0 := le_rfl
  hk_half := by norm_num
  hl_half := by norm_num
  hl1 := le_rfl

def exponentPair_half_half : ExponentPair where
  k := 1 / 2
  l := 1 / 2
  hk0 := by norm_num
  hk_half := le_rfl
  hl_half := le_rfl
  hl1 := by norm_num

def ExponentPair.processA (p : ExponentPair) : ExponentPair where
  k := p.k / (2 * p.k + 2)
  l := (p.k + p.l + 1) / (2 * p.k + 2)
  hk0 := div_nonneg p.hk0 (by linarith [p.hk0])
  hk_half := by
    rw [div_le_div_iff₀ (by linarith [p.hk0]) (by norm_num)]
    linarith
  hl_half := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith [p.hk0])]
    linarith [p.hl_half]
  hl1 := by
    rw [div_le_one (by linarith [p.hk0])]
    linarith [p.hk0, p.hl1]

def ExponentPair.processB (p : ExponentPair) : ExponentPair where
  k := p.l - 1 / 2
  l := p.k + 1 / 2
  hk0 := by linarith [p.hl_half]
  hk_half := by linarith [p.hl1]
  hl_half := by linarith [p.hk0]
  hl1 := by linarith [p.hk_half]

private theorem eq_exponentPair {p q : ExponentPair} (hk : p.k = q.k) (hl : p.l = q.l) : p = q := by
  cases p
  cases q
  simp_all

@[simp]
theorem exponentPair_zero_one_processB :
    exponentPair_zero_one.processB = exponentPair_half_half := by
  apply eq_exponentPair <;> simp [exponentPair_zero_one, exponentPair_half_half, ExponentPair.processB]
  norm_num

@[simp]
theorem exponentPair_zero_one_processA :
    exponentPair_zero_one.processA = exponentPair_zero_one := by
  apply eq_exponentPair <;> simp [exponentPair_zero_one, ExponentPair.processA]

end ExponentPairs

end AnalyticNumberTheory.ExponentialSums
