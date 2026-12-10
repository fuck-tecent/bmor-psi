import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.ExponentialSums.VanDerCorputPart1

noncomputable section

open Complex Finset MeasureTheory Set
open scoped BigOperators Topology
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.ExponentialSums

section OscillatoryIntegrals

lemma smVD_vanDerCorput_integral_first_deriv_mono_pos {F F' F'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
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
  · refine smVD_vanDerCorput_integral_first_deriv_mono_pos hab hm hF hF' hF''_cont hmono fun t ht => ?_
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
    refine smVD_vanDerCorput_integral_first_deriv_mono_pos hab hm hGF hGF' hF''_cont.neg hmono' fun t ht => ?_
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
            id <| add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 4 / (r * δ) + 2 * δ + 4 / (r * δ) := by linarith
        _ = 2 * δ + 8 / (r * δ) := by ring
        _ = 8 / Real.sqrt r := hδ_val

end OscillatoryIntegrals

section ProcessAAndProcessB

theorem vanDerCorput_weyl_differencing (f : ℝ → ℝ) (M N H : ℕ) (hH : 1 ≤ H) :
    (H : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      ((N : ℝ) + H) *
        (((N : ℝ) + H) +
          2 * ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
            ‖∑ n ∈ Finset.Ioc M (M + N - r),
              Complex.exp (2 * Real.pi * ((f ((n + r : ℕ) : ℝ) - f (n : ℝ) : ℝ) : ℂ) * Complex.I)‖) := by
  let extSum : ℤ → ℂ := fun n =>
    if (M : ℤ) < n ∧ n ≤ (M + N : ℤ) then smVD_vdcE (f (n : ℝ)) else 0
  have hS_eq :
      ∑ n ∈ Finset.Ioc M (M + N), smVD_vdcE (f (n : ℝ)) =
        ∑ n ∈ Finset.Ioc (M : ℤ) (M + N : ℤ), extSum n := by
    refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ioc] at hn ⊢; omega
    · intro n₁ _ n₂ _ h; exact Int.ofNat.inj h
    · intro z hz
      simp only [Finset.mem_Ioc] at hz
      refine ⟨z.toNat, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      simp [extSum, show (M : ℤ) < (n : ℤ) ∧ (n : ℤ) ≤ (M + N : ℤ) by omega]
  let BigI := Finset.Ioc ((M : ℤ) - H + 1) (M + N : ℤ)
  have hHS_eq :
      (H : ℂ) * ∑ n ∈ Finset.Ioc (M : ℤ) (M + N : ℤ), extSum n =
        ∑ n ∈ BigI, ∑ h ∈ Finset.range H, extSum (n + (h : ℤ)) := by
    have hswap :
        ∑ n ∈ BigI, ∑ h ∈ Finset.range H, extSum (n + (h : ℤ)) =
          ∑ h ∈ Finset.range H, ∑ n ∈ BigI, extSum (n + (h : ℤ)) := Finset.sum_comm
    rw [hswap]
    have hinner : ∀ h ∈ Finset.range H,
        ∑ n ∈ BigI, extSum (n + (h : ℤ)) = ∑ n ∈ Finset.Ioc (M : ℤ) (M + N : ℤ), extSum n := by
      intro h hh
      simp only [Finset.mem_range] at hh
      have hsplit : ∑ n ∈ BigI, extSum (n + (h : ℤ)) =
          ∑ k ∈ Finset.Ioc ((M : ℤ) - H + 1 + h) (M + N + h : ℤ), extSum k := by
        refine Finset.sum_bij (fun n _ => n + h) ?_ ?_ ?_ ?_
        · intro n hn; simp only [BigI, Finset.mem_Ioc] at hn ⊢; omega
        · intro n₁ _ n₂ _ heq; omega
        · intro k hk
          simp only [Finset.mem_Ioc] at hk
          refine ⟨k - h, Finset.mem_Ioc.mpr (by omega), by omega⟩
        · intro n _; rfl
      rw [hsplit]
      symm
      refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnot => ?_)
      · simp only [Finset.mem_Ioc] at hk ⊢; omega
      · simp only [Finset.mem_Ioc] at hk hnot
        have : ¬ ((M : ℤ) < k ∧ k ≤ (M + N : ℤ)) := by omega
        simp [extSum, this]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcs :
      (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc (M : ℤ) (M + N : ℤ), extSum n‖ ^ 2 ≤
        (BigI.card : ℝ) * ∑ n ∈ BigI, ‖∑ h ∈ Finset.range H, extSum (n + (h : ℤ))‖ ^ 2 := by
    have h1 : ‖(H : ℂ) * ∑ n ∈ Finset.Ioc (M : ℤ) (M + N : ℤ), extSum n‖ ^ 2 =
        (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc (M : ℤ) (M + N : ℤ), extSum n‖ ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, mul_pow]
    rw [← h1, hHS_eq]
    calc ‖∑ n ∈ BigI, ∑ h ∈ Finset.range H, extSum (n + (h : ℤ))‖ ^ 2
        ≤ (∑ n ∈ BigI, ‖∑ h ∈ Finset.range H, extSum (n + (h : ℤ))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (BigI.card : ℝ) * ∑ n ∈ BigI, ‖∑ h ∈ Finset.range H, extSum (n + (h : ℤ))‖ ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := BigI)
            (f := fun n => ‖∑ h ∈ Finset.range H, extSum (n + (h : ℤ))‖)
  have hBigI_card : (BigI.card : ℝ) ≤ (N : ℝ) + H := by
    have hcard : BigI.card ≤ N + H := by
      dsimp only [BigI]
      rw [Int.card_Ioc]
      omega
    exact_mod_cast hcard
  have hexp_sum :
      ∑ n ∈ BigI, ‖∑ h ∈ Finset.range H, extSum (n + (h : ℤ))‖ ^ 2 =
        (∑ n ∈ BigI, ∑ h ∈ Finset.range H, ‖extSum (n + (h : ℤ))‖ ^ 2) +
          2 * (∑ r ∈ Finset.Ico 1 H, (H - r : ℝ) *
            (∑ n ∈ Finset.Ioc M (M + N - r), smVD_vdcE (f ((n + r : ℕ) : ℝ) - f (n : ℝ))).re) := by
    have hsq_term : ∀ n ∈ BigI,
        (‖∑ h ∈ Finset.range H, extSum (n + (h : ℤ))‖ ^ 2 : ℝ) =
          (∑ h ∈ Finset.range H, ‖extSum (n + (h : ℤ))‖ ^ 2) +
            2 * ∑ r ∈ Finset.Ico 1 H, ∑ h ∈ Finset.range (H - r),
              (extSum (n + ((h + r : ℕ) : ℤ)) * star (extSum (n + (h : ℤ)))).re := by
      intro n _
      rw [← Complex.normSq_eq_norm_sq]
      have hre0 : Complex.normSq (∑ h ∈ Finset.range H, extSum (n + (h : ℤ))) =
          ((starRingEnd ℂ (∑ h ∈ Finset.range H, extSum (n + (h : ℤ)))) *
            (∑ h ∈ Finset.range H, extSum (n + (h : ℤ)))).re := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      rw [hre0]
      have hre : ((starRingEnd ℂ (∑ h ∈ Finset.range H, extSum (n + (h : ℤ)))) *
            (∑ h ∈ Finset.range H, extSum (n + (h : ℤ)))).re =
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            (extSum (n + (h₁ : ℤ)) * star (extSum (n + (h₂ : ℤ)))).re := by
        rw [map_sum, Finset.sum_mul]
        simp only [Finset.mul_sum, Complex.re_sum, ← Complex.star_def]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
        rw [mul_comm]
      have hsplit_pairs :
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
              (extSum (n + (h₁ : ℤ)) * star (extSum (n + (h₂ : ℤ)))).re =
            (∑ h ∈ Finset.range H, ‖extSum (n + (h : ℤ))‖ ^ 2) +
              2 * ∑ r ∈ Finset.Ico 1 H, ∑ h ∈ Finset.range (H - r),
                (extSum (n + ((h + r : ℕ) : ℤ)) * star (extSum (n + (h : ℤ)))).re := by
        let fpair : ℕ × ℕ → ℝ := fun p =>
          (extSum (n + (p.1 : ℤ)) * star (extSum (n + (p.2 : ℤ)))).re
        have hdiag : ∀ h ∈ Finset.range H, fpair (h, h) = ‖extSum (n + (h : ℤ))‖ ^ 2 := fun h _ => by
          dsimp only [fpair]
          rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
            Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hsymm : ∀ h₁ h₂ : ℕ, fpair (h₂, h₁) = fpair (h₁, h₂) := fun h₁ h₂ => by
          dsimp only [fpair]
          have hst : extSum (n + (h₂ : ℤ)) * star (extSum (n + (h₁ : ℤ))) =
              star (extSum (n + (h₁ : ℤ)) * star (extSum (n + (h₂ : ℤ)))) := by
            simp [mul_comm]
          rw [hst, Complex.star_def, Complex.conj_re]
        let S := Finset.range H ×ˢ Finset.range H
        let Sdiag := S.filter (fun p => p.1 = p.2)
        let Sup := S.filter (fun p => p.2 < p.1)
        let Slo := S.filter (fun p => p.1 < p.2)
        have hpart : S = Sdiag ∪ (Sup ∪ Slo) := by
          ext p
          simp only [Sdiag, Sup, Slo, Finset.mem_filter, Finset.mem_union]
          rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
          · have h1 : p.1 ≠ p.2 := hlt.ne
            have h2 : ¬ p.2 < p.1 := hlt.not_gt
            tauto
          · have h1 : ¬ p.2 < p.1 := by omega
            have h2 : ¬ p.1 < p.2 := by omega
            tauto
          · have h1 : p.1 ≠ p.2 := hgt.ne'
            have h2 : ¬ p.1 < p.2 := hgt.not_gt
            tauto
        have hd1 : Disjoint Sdiag (Sup ∪ Slo) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Sdiag, Sup, Slo, Finset.mem_filter, Finset.mem_union] at h1 h2
          omega
        have hd2 : Disjoint Sup Slo := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Sup, Slo, Finset.mem_filter] at h1 h2
          omega
        have hS_eq : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, fpair (h₁, h₂) =
            ∑ p ∈ S, fpair p :=
          (Finset.sum_product' (Finset.range H) (Finset.range H) (fun h₁ h₂ => fpair (h₁, h₂))).symm
        rw [hS_eq, hpart, Finset.sum_union hd1, Finset.sum_union hd2]
        have hdiag_sum : ∑ p ∈ Sdiag, fpair p = ∑ h ∈ Finset.range H, ‖extSum (n + (h : ℤ))‖ ^ 2 := by
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro p hp; simp only [Sdiag, S, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Sdiag, Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext heq (by omega)
          · intro h hh
            refine ⟨(h, h), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hh, hh⟩, rfl⟩, rfl⟩
          · intro p hp
            simp only [Sdiag, S, Finset.mem_filter, Finset.mem_product] at hp
            rw [show p = (p.1, p.1) from Prod.ext rfl hp.2.symm]
            exact hdiag p.1 hp.1.1
        have hlo_eq_up : ∑ p ∈ Slo, fpair p = ∑ p ∈ Sup, fpair p := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Slo, Sup, S, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
          · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
          · intro p hp
            simp only [Slo, Sup, S, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
          · intro p _; exact (hsymm p.1 p.2).symm
        have hup_eq : ∑ p ∈ Sup, fpair p =
            ∑ r ∈ Finset.Ico 1 H, ∑ h ∈ Finset.range (H - r), fpair (h + r, h) := by
          rw [Finset.sum_sigma' (Finset.Ico 1 H) (fun r => Finset.range (H - r))
            (fun r h => fpair (h + r, h))]
          refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Sup, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            refine Finset.mem_sigma.mpr ?_
            dsimp only
            exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_range.mpr (by omega)⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Sup, Finset.mem_filter] at hp₁ hp₂
            have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Sigma.fst heq
            have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd heq
            exact Prod.ext (by omega) h2
          · intro ⟨r, h⟩ hq
            simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hq
            refine ⟨(h + r, h), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
                Finset.mem_range.mpr (by omega)⟩, by omega⟩, ?_⟩
            dsimp only
            rw [Nat.add_sub_cancel_left]
          · intro p hp
            simp only [Sup, Finset.mem_filter] at hp
            congr 1; exact Prod.ext (by dsimp only; omega) rfl
        rw [hdiag_sum, hlo_eq_up, hup_eq]
        ring
      rw [hre, hsplit_pairs]
    rw [Finset.sum_congr rfl hsq_term, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_Ico] at hr
    rw [Finset.sum_comm]
    have hshift_r : ∀ h ∈ Finset.range (H - r),
        ∑ n ∈ BigI, (extSum (n + ((h + r : ℕ) : ℤ)) * star (extSum (n + (h : ℤ)))).re =
          (∑ k ∈ Finset.Ioc M (M + N - r), smVD_vdcE (f ((k + r : ℕ) : ℝ) - f (k : ℝ))).re := by
      intro h hh
      simp only [Finset.mem_range] at hh
      simp only [← Complex.re_sum]
      congr 1
      have hreidx :
          ∑ n ∈ BigI, extSum (n + ((h + r : ℕ) : ℤ)) * star (extSum (n + (h : ℤ))) =
            ∑ k ∈ Finset.Ioc ((M : ℤ) - H + 1 + h) (M + N + h : ℤ),
              extSum (k + (r : ℤ)) * star (extSum k) := by
        refine Finset.sum_bij (fun n _ => n + (h : ℤ)) ?_ ?_ ?_ ?_
        · intro n hn; simp only [BigI, Finset.mem_Ioc] at hn ⊢; omega
        · intro n₁ _ n₂ _ heq; omega
        · intro k hk
          simp only [Finset.mem_Ioc] at hk
          refine ⟨k - (h : ℤ), Finset.mem_Ioc.mpr (by omega), by omega⟩
        · intro n _; congr 2; push_cast; ring
      rw [hreidx]
      have hsub : Finset.Ioc (M : ℤ) ((M + N : ℤ) - r) ⊆
          Finset.Ioc ((M : ℤ) - H + 1 + h) (M + N + h : ℤ) := by
        intro k hk; simp only [Finset.mem_Ioc] at hk ⊢; omega
      have hEq1 :
          ∑ k ∈ Finset.Ioc ((M : ℤ) - H + 1 + h) (M + N + h : ℤ),
              extSum (k + (r : ℤ)) * star (extSum k) =
            ∑ k ∈ Finset.Ioc (M : ℤ) ((M + N : ℤ) - r),
              extSum (k + (r : ℤ)) * star (extSum k) := by
        symm
        refine Finset.sum_subset hsub fun k hk hnot => ?_
        simp only [Finset.mem_Ioc] at hk hnot
        by_cases hk_mem : (M : ℤ) < k ∧ k ≤ (M + N : ℤ)
        · have hkr : ¬ ((M : ℤ) < k + (r : ℤ) ∧ k + (r : ℤ) ≤ (M + N : ℤ)) := by omega
          simp [extSum, hkr]
        · simp [extSum, hk_mem]
      rw [hEq1]
      refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ioc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_Ioc] at hk₁ hk₂
        omega
      · intro k hk
        simp only [Finset.mem_Ioc] at hk
        refine ⟨(k : ℤ), Finset.mem_Ioc.mpr (by omega), by simp⟩
      · intro k hk
        simp only [Finset.mem_Ioc] at hk
        have h1 : (M : ℤ) < k ∧ k ≤ (M + N : ℤ) := by omega
        have h2 : (M : ℤ) < k + (r : ℤ) ∧ k + (r : ℤ) ≤ (M + N : ℤ) := by omega
        simp only [extSum, h1, h2, and_self, ↓reduceIte, smVD_star_vdcE, ← smVD_vdcE_add]
        congr 1
        have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
          have : (k.toNat : ℤ) = k := by omega
          exact_mod_cast this
        rw [Nat.cast_add, hk_cast]
        push_cast
        ring
    rw [Finset.sum_congr rfl hshift_r, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Nat.cast_sub hr.2.le]
  have hdiag_bd : ∑ n ∈ BigI, ∑ h ∈ Finset.range H, ‖extSum (n + (h : ℤ))‖ ^ 2 ≤
      (H : ℝ) * (N : ℝ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ h ∈ Finset.range H,
        ∑ n ∈ BigI, ‖extSum (n + (h : ℤ))‖ ^ 2 ≤ (N : ℝ) := by
      intro h hh
      simp only [Finset.mem_range] at hh
      have hreidx : ∑ n ∈ BigI, ‖extSum (n + (h : ℤ))‖ ^ 2 =
          ∑ k ∈ Finset.Ioc ((M : ℤ) - H + 1 + h) (M + N + h : ℤ), ‖extSum k‖ ^ 2 := by
        refine Finset.sum_bij (fun n _ => n + (h : ℤ)) ?_ ?_ ?_ ?_
        · intro n hn; simp only [BigI, Finset.mem_Ioc] at hn ⊢; omega
        · intro n₁ _ n₂ _ heq; omega
        · intro k hk; simp only [Finset.mem_Ioc] at hk; refine ⟨k - (h : ℤ), Finset.mem_Ioc.mpr (by omega), by omega⟩
        · intro n _; rfl
      rw [hreidx]
      have hsub : Finset.Ioc (M : ℤ) (M + N : ℤ) ⊆
          Finset.Ioc ((M : ℤ) - H + 1 + h) (M + N + h : ℤ) := by
        intro k hk; simp only [Finset.mem_Ioc] at hk ⊢; omega
      have hEq : ∑ k ∈ Finset.Ioc ((M : ℤ) - H + 1 + h) (M + N + h : ℤ), ‖extSum k‖ ^ 2 =
          ∑ k ∈ Finset.Ioc (M : ℤ) (M + N : ℤ), ‖extSum k‖ ^ 2 := by
        symm
        refine Finset.sum_subset hsub fun k hk hnot => ?_
        simp only [Finset.mem_Ioc] at hk hnot
        have : ¬ ((M : ℤ) < k ∧ k ≤ (M + N : ℤ)) := by omega
        simp [extSum, this]
      rw [hEq]
      exact le_of_eq (calc
        ∑ k ∈ Finset.Ioc (M : ℤ) (M + N : ℤ), ‖extSum k‖ ^ 2
          = ∑ _k ∈ Finset.Ioc (M : ℤ) (M + N : ℤ), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp only [Finset.mem_Ioc] at hk
            simp [extSum, hk, smVD_norm_vdcE]
        _ = (N : ℝ) := by
            have hcard : (Finset.Ioc (M : ℤ) (M + N : ℤ)).card = N := by
              rw [Int.card_Ioc]; omega
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard])
    calc ∑ h ∈ Finset.range H, ∑ n ∈ BigI, ‖extSum (n + (h : ℤ))‖ ^ 2
        ≤ ∑ _h ∈ Finset.range H, (N : ℝ) := Finset.sum_le_sum hinner
      _ = (H : ℝ) * (N : ℝ) := by simp
  have hH_pos : (0 : ℝ) < H := by positivity
  have hmain_sq :
      (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc M (M + N), smVD_vdcE (f (n : ℝ))‖ ^ 2 ≤
        ((N : ℝ) + H) * ((H : ℝ) * ((N : ℝ) + H) +
          2 * (H : ℝ) * ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
            ‖∑ n ∈ Finset.Ioc M (M + N - r), smVD_vdcE (f ((n + r : ℕ) : ℝ) - f (n : ℝ))‖) := by
    rw [hS_eq]
    refine hcs.trans ?_
    refine mul_le_mul hBigI_card ?_ (by positivity) (by positivity)
    rw [hexp_sum]
    have hre_le :
        ∑ r ∈ Finset.Ico 1 H, ((H : ℝ) - r) *
            (∑ n ∈ Finset.Ioc M (M + N - r), smVD_vdcE (f ((n + r : ℕ) : ℝ) - f (n : ℝ))).re ≤
          (H : ℝ) * ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
            ‖∑ n ∈ Finset.Ioc M (M + N - r), smVD_vdcE (f ((n + r : ℕ) : ℝ) - f (n : ℝ))‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      simp only [Finset.mem_Ico] at hr
      have hfac : (H : ℝ) * (1 - (r : ℝ) / H) = (H : ℝ) - r := by
        field_simp [hH_pos.ne']
      rw [← mul_assoc, hfac]
      exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by
        have : (r : ℝ) ≤ H := by exact_mod_cast hr.2.le
        linarith)
    have hN_le : (H : ℝ) * (N : ℝ) ≤ (H : ℝ) * ((N : ℝ) + H) := by gcongr; linarith
    linarith [hdiag_bd, hre_le, hN_le]
  have hdiv := (div_le_div_iff_of_pos_right hH_pos).mpr hmain_sq
  have h1 : ((H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc M (M + N), smVD_vdcE (f (n : ℝ))‖ ^ 2) / (H : ℝ) =
      (H : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), smVD_vdcE (f (n : ℝ))‖ ^ 2 := by
    field_simp [hH_pos.ne']
  have h2 : (((N : ℝ) + H) * ((H : ℝ) * ((N : ℝ) + H) +
        2 * (H : ℝ) * ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
          ‖∑ n ∈ Finset.Ioc M (M + N - r), smVD_vdcE (f ((n + r : ℕ) : ℝ) - f (n : ℝ))‖)) / (H : ℝ) =
      ((N : ℝ) + H) * (((N : ℝ) + H) +
        2 * ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
          ‖∑ n ∈ Finset.Ioc M (M + N - r), smVD_vdcE (f ((n + r : ℕ) : ℝ) - f (n : ℝ))‖) := by
    field_simp [hH_pos.ne']
  change (H : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), smVD_vdcE (f (n : ℝ))‖ ^ 2 ≤ _
  linarith [hdiv, h1, h2]

lemma smVD_vanDerCorput_A_process_step_algebra
    {C₁ k l lam₁ a H S : ℝ}
    (hC₁ : 1 ≤ C₁) (hk0 : 0 ≤ k) (hlam_pos : 0 < lam₁) (ha_pos : 0 < a) (hH_pos : 0 < H)
    (hS_nn : 0 ≤ S)
    (hH_ge_half : a ^ ((k + 1 - l) / (k + 1)) * lam₁ ^ (-k / (k + 1)) / 2 ≤ H)
    (hH_le_Hreal : H ≤ a ^ ((k + 1 - l) / (k + 1)) * lam₁ ^ (-k / (k + 1)))
    (hsq_S : S ^ 2 ≤ 4 * a ^ 2 / H + 4 * C₁ * a * (H * lam₁ / a) ^ k * a ^ l) :
    S ≤ 4 * Real.sqrt C₁ * (lam₁ ^ (k / (2 * k + 2)) * a ^ ((k + l + 1) / (2 * k + 2)) +
      a ^ (1 / 2 : ℝ)) := by
  let Hreal : ℝ := a ^ ((k + 1 - l) / (k + 1)) * lam₁ ^ (-k / (k + 1))
  have hHreal_pos : 0 < Hreal :=
    mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hlam_pos _)
  have hk1_ne : k + 1 ≠ 0 := by linarith only [hk0]
  have hmon1 : a ^ 2 / Hreal = lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1)) := by
    dsimp only [Hreal]
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg ha_pos.le, ← Real.rpow_neg hlam_pos.le]
    calc a ^ 2 * (a ^ (-((k + 1 - l) / (k + 1))) * lam₁ ^ (-(-k / (k + 1))))
        = lam₁ ^ (k / (k + 1)) * (a ^ (2 : ℝ) * a ^ (-((k + 1 - l) / (k + 1)))) := by
          rw [← Real.rpow_natCast a 2]
          have hnegk : -(-k / (k + 1)) = k / (k + 1) := by ring
          rw [hnegk]
          ring
      _ = lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1)) := by
          rw [← Real.rpow_add ha_pos]
          congr 2
          field_simp [hk1_ne]
          ring
  have hmon2 : a * (Hreal * lam₁ / a) ^ k * a ^ l =
      lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1)) := by
    have hratio : Hreal * lam₁ / a =
        a ^ (-l / (k + 1)) * lam₁ ^ (1 / (k + 1)) := by
      dsimp only [Hreal]
      have hexp_a : (k + 1 - l) / (k + 1) + (-1 : ℝ) = -l / (k + 1) := by
        field_simp [hk1_ne]; ring
      have hexp_lam : -k / (k + 1) + (1 : ℝ) = 1 / (k + 1) := by
        field_simp [hk1_ne]; ring
      calc (a ^ ((k + 1 - l) / (k + 1)) * lam₁ ^ (-k / (k + 1))) * lam₁ / a
          = (a ^ ((k + 1 - l) / (k + 1)) * a ^ (-1 : ℝ)) *
              (lam₁ ^ (-k / (k + 1)) * lam₁ ^ (1 : ℝ)) := by
            rw [Real.rpow_neg_one, Real.rpow_one, div_eq_mul_inv]; ring
        _ = a ^ (-l / (k + 1)) * lam₁ ^ (1 / (k + 1)) := by
            rw [← Real.rpow_add ha_pos, hexp_a, ← Real.rpow_add hlam_pos, hexp_lam]
    rw [hratio, Real.mul_rpow (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg hlam_pos.le _),
      ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hlam_pos.le]
    have hexp_tot : (1 : ℝ) + (-l / (k + 1) * k) + l = (k + l + 1) / (k + 1) := by
      field_simp [hk1_ne]; ring
    calc a * (a ^ (-l / (k + 1) * k) * lam₁ ^ (1 / (k + 1) * k)) * a ^ l
        = lam₁ ^ (k / (k + 1)) * (a ^ (1 : ℝ) * a ^ (-l / (k + 1) * k) * a ^ l) := by
          rw [Real.rpow_one, show (1 / (k + 1) * k : ℝ) = k / (k + 1) by ring]; ring
      _ = lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1)) := by
          rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos, hexp_tot]
  have hterm1 : 4 * a ^ 2 / H ≤ 8 * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))) := by
    have hdiv : a ^ 2 / H ≤ 2 * (a ^ 2 / Hreal) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hH_pos hHreal_pos]
      calc a ^ 2 * Hreal = a ^ 2 * (2 * (Hreal / 2)) := by ring
        _ ≤ a ^ 2 * (2 * H) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_ge_half zero_le_two) (sq_nonneg _)
        _ = 2 * a ^ 2 * H := by ring
    rw [hmon1] at hdiv
    have h4 : 4 * (a ^ 2 / H) = 4 * a ^ 2 / H := by ring
    linarith only [hdiv, h4]
  have hterm2 : 4 * C₁ * a * (H * lam₁ / a) ^ k * a ^ l ≤
      4 * C₁ * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))) := by
    have hH_rpow : (H * lam₁ / a) ^ k ≤ (Hreal * lam₁ / a) ^ k := by
      refine Real.rpow_le_rpow (div_nonneg (mul_nonneg hH_pos.le hlam_pos.le) ha_pos.le) ?_ hk0
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hH_le_Hreal hlam_pos.le) ha_pos.le
    have hc4_nn : 0 ≤ 4 * C₁ * a := mul_nonneg (mul_nonneg zero_le_four (by linarith only [hC₁])) ha_pos.le
    calc 4 * C₁ * a * (H * lam₁ / a) ^ k * a ^ l
        ≤ 4 * C₁ * a * (Hreal * lam₁ / a) ^ k * a ^ l := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_rpow hc4_nn)
            (Real.rpow_nonneg ha_pos.le _)
      _ = 4 * C₁ * (a * (Hreal * lam₁ / a) ^ k * a ^ l) := by ring
      _ = 4 * C₁ * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))) := by rw [hmon2]
  have hS_sq : S ^ 2 ≤ 16 * C₁ * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))) := by
    have hposM : 0 ≤ lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1)) :=
      mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (Real.rpow_nonneg ha_pos.le _)
    have hcomb : (8 + 4 * C₁) * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))) ≤
        16 * C₁ * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith only [hC₁]) hposM
    calc S ^ 2
        ≤ 4 * a ^ 2 / H + 4 * C₁ * a * (H * lam₁ / a) ^ k * a ^ l := hsq_S
      _ ≤ 8 * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))) +
            4 * C₁ * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))) :=
          id <| add_le_add hterm1 hterm2
      _ = (8 + 4 * C₁) * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))) := by ring
      _ ≤ 16 * C₁ * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))) := hcomb
  have hroot := Real.sqrt_le_sqrt hS_sq
  have h16C : 0 ≤ 16 * C₁ := by linarith only [hC₁]
  have hlamk_nn : 0 ≤ lam₁ ^ (k / (k + 1)) := Real.rpow_nonneg hlam_pos.le _
  have hexp1 : k / (k + 1) * (1 / 2) = k / (2 * k + 2) := by
    rw [div_mul_div_comm, mul_one, show (k + 1) * 2 = 2 * k + 2 by ring]
  have hexp2 : (k + l + 1) / (k + 1) * (1 / 2) = (k + l + 1) / (2 * k + 2) := by
    rw [div_mul_div_comm, mul_one, show (k + 1) * 2 = 2 * k + 2 by ring]
  have hrhs_eq :
      Real.sqrt (16 * C₁ * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1)))) =
        4 * Real.sqrt C₁ * (lam₁ ^ (k / (2 * k + 2)) * a ^ ((k + l + 1) / (2 * k + 2))) := by
    calc Real.sqrt (16 * C₁ * (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))))
        = Real.sqrt (16 * C₁) *
            Real.sqrt (lam₁ ^ (k / (k + 1)) * a ^ ((k + l + 1) / (k + 1))) :=
          Real.sqrt_mul h16C _
      _ = (Real.sqrt 16 * Real.sqrt C₁) *
            (Real.sqrt (lam₁ ^ (k / (k + 1))) * Real.sqrt (a ^ ((k + l + 1) / (k + 1)))) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16) C₁, Real.sqrt_mul hlamk_nn _]
      _ = (4 * Real.sqrt C₁) *
            ((lam₁ ^ (k / (k + 1))) ^ (1 / 2 : ℝ) * (a ^ ((k + l + 1) / (k + 1))) ^ (1 / 2 : ℝ)) := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq zero_le_four,
            Real.sqrt_eq_rpow (lam₁ ^ (k / (k + 1))),
            Real.sqrt_eq_rpow (a ^ ((k + l + 1) / (k + 1)))]
      _ = 4 * Real.sqrt C₁ * (lam₁ ^ (k / (2 * k + 2)) * a ^ ((k + l + 1) / (2 * k + 2))) := by
          rw [← Real.rpow_mul hlam_pos.le, ← Real.rpow_mul ha_pos.le, hexp1, hexp2]
  have hS_le :
      S ≤ 4 * Real.sqrt C₁ * (lam₁ ^ (k / (2 * k + 2)) * a ^ ((k + l + 1) / (2 * k + 2))) := by
    have hsq_norm : Real.sqrt (S ^ 2) = S := Real.sqrt_sq hS_nn
    exact hsq_norm ▸ hroot.trans_eq hrhs_eq
  exact hS_le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg ha_pos.le _))
    (mul_nonneg zero_le_four (Real.sqrt_nonneg C₁)))

theorem vanDerCorput_A_process_step {f : ℝ → ℝ} {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    {lam₁ C₁ k l : ℝ} (hlam : 1 / 2 < lam₁) (hC₁ : 1 ≤ C₁)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2) (hl0 : 1 / 2 ≤ l) (_hl1 : l ≤ 1)
    (hdiff : ∀ r : ℕ, 1 ≤ r →
      ‖∑ n ∈ Finset.Ioc a (a + d - r),
        Complex.exp (2 * Real.pi * ((f ((n + r : ℕ) : ℝ) - f (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
        C₁ * ((r : ℝ) * lam₁ / (a : ℝ)) ^ k * (a : ℝ) ^ l) :
    ‖∑ n ∈ Finset.Ioc a (a + d), Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ≤
      4 * Real.sqrt C₁ * (lam₁ ^ (k / (2 * k + 2)) * (a : ℝ) ^ ((k + l + 1) / (2 * k + 2)) +
        (a : ℝ) ^ (1 / 2 : ℝ)) := by
  let Snorm := ‖∑ n ∈ Finset.Ioc a (a + d), smVD_vdcE (f (n : ℝ))‖
  have ha_pos : (0 : ℝ) < a := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hda_R : (d : ℝ) ≤ a := by exact_mod_cast hda
  have hlam_pos : 0 < lam₁ := by linarith
  let Hreal : ℝ := (a : ℝ) ^ ((k + 1 - l) / (k + 1)) * lam₁ ^ (-k / (k + 1))
  have hHreal_pos : 0 < Hreal := by positivity
  have htriv : Snorm ≤ (a : ℝ) := by
    calc Snorm ≤ (d : ℝ) := by
          dsimp only [Snorm]
          refine (norm_sum_le _ _).trans_eq ?_
          simp [smVD_norm_vdcE, Nat.card_Ioc]
      _ ≤ a := hda_R
  have hC_ge : 1 ≤ Real.sqrt C₁ := by simpa using Real.sqrt_le_sqrt hC₁
  have hM_nonneg : 0 ≤ lam₁ ^ (k / (2 * k + 2)) * (a : ℝ) ^ ((k + l + 1) / (2 * k + 2)) := by
    positivity
  have ha_half_nonneg : 0 ≤ (a : ℝ) ^ (1 / 2 : ℝ) := by positivity
  by_cases hH_lt1 : Hreal < 1
  · have ha_sq : (a : ℝ) ^ 2 ≤ lam₁ ^ (k / (k + 1)) * (a : ℝ) ^ ((k + l + 1) / (k + 1)) := by
      have h1 : (1 : ℝ) < lam₁ ^ (k / (k + 1)) * (a : ℝ) ^ ((l - k - 1) / (k + 1)) := by
        have hinv : Hreal⁻¹ = (a : ℝ) ^ ((l - k - 1) / (k + 1)) * lam₁ ^ (k / (k + 1)) := by
          dsimp only [Hreal]
          rw [mul_inv, ← Real.rpow_neg ha_pos.le, ← Real.rpow_neg hlam_pos.le]
          congr 1 <;> congr 1 <;> ring
        rw [mul_comm, ← hinv]
        exact one_lt_inv_iff₀.mpr ⟨hHreal_pos, hH_lt1⟩
      have ha2_pos : 0 < (a : ℝ) ^ 2 := by positivity
      calc (a : ℝ) ^ 2 = (a : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (a : ℝ) ^ 2 * (lam₁ ^ (k / (k + 1)) * (a : ℝ) ^ ((l - k - 1) / (k + 1))) :=
            mul_le_mul_of_nonneg_left h1.le ha2_pos.le
        _ = lam₁ ^ (k / (k + 1)) * ((a : ℝ) ^ (2 : ℝ) * (a : ℝ) ^ ((l - k - 1) / (k + 1))) := by
            rw [← Real.rpow_natCast (a : ℝ) 2]; ring
        _ = lam₁ ^ (k / (k + 1)) * (a : ℝ) ^ ((k + l + 1) / (k + 1)) := by
            rw [← Real.rpow_add ha_pos]
            congr 2
            field_simp [show (k + 1 : ℝ) ≠ 0 by positivity]
            ring
    have ha_root := Real.sqrt_le_sqrt ha_sq
    rw [Real.sqrt_sq ha_pos.le, Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hlam_pos.le, ← Real.rpow_mul ha_pos.le] at ha_root
    have hk1_ne0 : k + 1 ≠ 0 := by positivity
    have hexp1 : k / (k + 1) * (1 / 2) = k / (2 * k + 2) := by field_simp [hk1_ne0]
    have hexp2 : (k + l + 1) / (k + 1) * (1 / 2) = (k + l + 1) / (2 * k + 2) := by
      field_simp [hk1_ne0]
    rw [hexp1, hexp2] at ha_root
    calc Snorm ≤ (a : ℝ) := htriv
      _ ≤ lam₁ ^ (k / (2 * k + 2)) * (a : ℝ) ^ ((k + l + 1) / (2 * k + 2)) := ha_root
      _ ≤ 4 * Real.sqrt C₁ * (lam₁ ^ (k / (2 * k + 2)) * (a : ℝ) ^ ((k + l + 1) / (2 * k + 2)) +
            (a : ℝ) ^ (1 / 2 : ℝ)) := by nlinarith
  have hHreal_ge1 : 1 ≤ Hreal := not_lt.mp hH_lt1
  let H : ℕ := ⌊Hreal⌋₊
  have hH1 : 1 ≤ H := Nat.floor_pos.mpr hHreal_ge1
  have hH_pos : (0 : ℝ) < H := by positivity
  have hH_le_Hreal : (H : ℝ) ≤ Hreal := Nat.floor_le hHreal_pos.le
  have hH_ge_half : Hreal / 2 ≤ (H : ℝ) := by
    have hlt : Hreal < (H : ℝ) + 1 := Nat.lt_floor_add_one Hreal
    have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    linarith
  by_cases hH_gt : (a : ℝ) < (H : ℝ)
  · have ha_lt_H : (a : ℝ) < Hreal := hH_gt.trans_le hH_le_Hreal
    have ha_pow : (a : ℝ) ^ ((k + 1 - l) / (k + 1)) ≤ (a : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (a : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) (by
        rw [div_le_one (by positivity)]; linarith)
    have hlam_pow : lam₁ ^ (-k / (k + 1)) ≤ 2 := by
      have : lam₁ ^ (-k / (k + 1)) = (lam₁⁻¹) ^ (k / (k + 1)) := by
        rw [Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le]
        congr 1; ring
      rw [this]
      have hinv2 : lam₁⁻¹ ≤ 2 := by rw [inv_le_comm₀ hlam_pos two_pos]; linarith
      calc (lam₁⁻¹) ^ (k / (k + 1)) ≤ (2 : ℝ) ^ (k / (k + 1)) :=
            Real.rpow_le_rpow (by positivity) hinv2 (by positivity)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by
            rw [div_le_one (by positivity)]; linarith)
        _ = 2 := Real.rpow_one 2
    have ha_l_lt2 : (a : ℝ) ^ (l / (k + 1)) < 2 := by
      have hH_ub : Hreal ≤ (a : ℝ) ^ ((k + 1 - l) / (k + 1)) * 2 :=
        mul_le_mul_of_nonneg_left hlam_pow (by positivity)
      have ha_mul : (a : ℝ) ^ ((k + 1 - l) / (k + 1)) * (a : ℝ) ^ (l / (k + 1)) = (a : ℝ) := by
        rw [← Real.rpow_add ha_pos]
        have hexp : (k + 1 - l) / (k + 1) + l / (k + 1) = 1 := by
          field_simp [show (k + 1 : ℝ) ≠ 0 by positivity]; ring
        rw [hexp, Real.rpow_one]
      have ha_lt_mul : (a : ℝ) ^ ((k + 1 - l) / (k + 1)) * (a : ℝ) ^ (l / (k + 1)) <
          (a : ℝ) ^ ((k + 1 - l) / (k + 1)) * 2 := by
        rw [ha_mul]
        exact ha_lt_H.trans_le hH_ub
      exact lt_of_mul_lt_mul_left ha_lt_mul (by positivity)
    have hthird_le : (1 / 3 : ℝ) ≤ l / (k + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have ha_third_lt2 : (a : ℝ) ^ (1 / 3 : ℝ) < 2 :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) hthird_le) ha_l_lt2
    have ha_lt8 : (a : ℝ) < 8 := by
      have hpow : ((a : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < 2 ^ 3 :=
        pow_lt_pow_left₀ ha_third_lt2 (by positivity) (by norm_num)
      have hcube : ((a : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (a : ℝ) := by
        rw [← Real.rpow_natCast ((a : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul ha_pos.le]
        norm_num
      linarith
    have ha_lt9 : (a : ℝ) < 3 ^ 2 := by linarith
    have ha_sqrt_lt3 : (a : ℝ) ^ (1 / 2 : ℝ) < 3 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt' (by norm_num)).mpr ha_lt9
    have ha_eq_sq : (a : ℝ) = (a : ℝ) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have ha_le_3sqrt : (a : ℝ) ≤ 3 * (a : ℝ) ^ (1 / 2 : ℝ) := by
      calc (a : ℝ) = (a : ℝ) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (1 / 2 : ℝ) := ha_eq_sq
        _ ≤ 3 * (a : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right ha_sqrt_lt3.le ha_half_nonneg
    calc Snorm ≤ (a : ℝ) := htriv
      _ ≤ 3 * (a : ℝ) ^ (1 / 2 : ℝ) := ha_le_3sqrt
      _ ≤ 4 * Real.sqrt C₁ * (lam₁ ^ (k / (2 * k + 2)) * (a : ℝ) ^ ((k + l + 1) / (2 * k + 2)) +
            (a : ℝ) ^ (1 / 2 : ℝ)) := by nlinarith
  · have hH_le_a : (H : ℝ) ≤ (a : ℝ) := not_lt.mp hH_gt
    have hvd := vanDerCorput_weyl_differencing f a d H hH1
    have hsum_diff :
        ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
            ‖∑ n ∈ Finset.Ioc a (a + d - r), smVD_vdcE (f ((n + r : ℕ) : ℝ) - f (n : ℝ))‖ ≤
          (H : ℝ) * (C₁ * ((H : ℝ) * lam₁ / (a : ℝ)) ^ k * (a : ℝ) ^ l) := by
      calc ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
              ‖∑ n ∈ Finset.Ioc a (a + d - r), smVD_vdcE (f ((n + r : ℕ) : ℝ) - f (n : ℝ))‖
          ≤ ∑ r ∈ Finset.Ico 1 H, 1 * (C₁ * ((r : ℝ) * lam₁ / (a : ℝ)) ^ k * (a : ℝ) ^ l) := by
            refine Finset.sum_le_sum fun r hr => ?_
            simp only [Finset.mem_Ico] at hr
            have h1 : 1 - (r : ℝ) / H ≤ 1 := by
              have : 0 ≤ (r : ℝ) / H := by positivity
              linarith
            have h2 : 0 ≤ 1 - (r : ℝ) / H := by
              have : (r : ℝ) / H ≤ 1 := (div_le_one hH_pos).mpr (by exact_mod_cast hr.2.le)
              linarith
            exact mul_le_mul h1 (hdiff r hr.1) (norm_nonneg _) zero_le_one
        _ ≤ ∑ _r ∈ Finset.Ico 1 H, (C₁ * ((H : ℝ) * lam₁ / (a : ℝ)) ^ k * (a : ℝ) ^ l) := by
            refine Finset.sum_le_sum fun r hr => ?_
            simp only [Finset.mem_Ico] at hr
            rw [one_mul]
            gcongr
            exact_mod_cast hr.2.le
        _ ≤ (H : ℝ) * (C₁ * ((H : ℝ) * lam₁ / (a : ℝ)) ^ k * (a : ℝ) ^ l) := by
            simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            gcongr
            exact_mod_cast Nat.sub_le H 1
    have hdH : (d : ℝ) + (H : ℝ) ≤ 2 * (a : ℝ) := by linarith
    have hsq_S : Snorm ^ 2 ≤
        4 * (a : ℝ) ^ 2 / H + 4 * C₁ * (a : ℝ) * ((H : ℝ) * lam₁ / (a : ℝ)) ^ k * (a : ℝ) ^ l := by
      have hmul : (H : ℝ) * Snorm ^ 2 ≤
          (2 * (a : ℝ)) * (2 * (a : ℝ) + 2 * (H : ℝ) * (C₁ * ((H : ℝ) * lam₁ / (a : ℝ)) ^ k * (a : ℝ) ^ l)) := by
        calc (H : ℝ) * Snorm ^ 2
            ≤ ((d : ℝ) + H) * (((d : ℝ) + H) +
                2 * ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
                  ‖∑ n ∈ Finset.Ioc a (a + d - r), smVD_vdcE (f ((n + r : ℕ) : ℝ) - f (n : ℝ))‖) := hvd
          _ ≤ (2 * (a : ℝ)) * (2 * (a : ℝ) +
                2 * ((H : ℝ) * (C₁ * ((H : ℝ) * lam₁ / (a : ℝ)) ^ k * (a : ℝ) ^ l))) := by
              have hnonneg : 0 ≤ (d : ℝ) + (H : ℝ) +
                  2 * ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
                    ‖∑ n ∈ Finset.Ioc a (a + d - r), smVD_vdcE (f ((n + r : ℕ) : ℝ) - f (n : ℝ))‖ := by
                refine add_nonneg (by positivity) (mul_nonneg zero_le_two (Finset.sum_nonneg fun r hr => ?_))
                simp only [Finset.mem_Ico] at hr
                have hle1 : (r : ℝ) / H ≤ 1 := (div_le_one hH_pos).mpr (by exact_mod_cast hr.2.le)
                exact mul_nonneg (by linarith) (norm_nonneg _)
              exact mul_le_mul hdH (add_le_add hdH (mul_le_mul_of_nonneg_left hsum_diff zero_le_two))
                hnonneg (by positivity)
          _ = (2 * (a : ℝ)) * (2 * (a : ℝ) +
                2 * (H : ℝ) * (C₁ * ((H : ℝ) * lam₁ / (a : ℝ)) ^ k * (a : ℝ) ^ l)) := by ring
      have hdiv := (div_le_div_iff_of_pos_right hH_pos).mpr hmul
      have h1 : ((H : ℝ) * Snorm ^ 2) / H = Snorm ^ 2 := by field_simp [hH_pos.ne']
      have h2 : ((2 * (a : ℝ)) * (2 * (a : ℝ) +
            2 * (H : ℝ) * (C₁ * ((H : ℝ) * lam₁ / (a : ℝ)) ^ k * (a : ℝ) ^ l))) / H =
          4 * (a : ℝ) ^ 2 / H + 4 * C₁ * (a : ℝ) * ((H : ℝ) * lam₁ / (a : ℝ)) ^ k * (a : ℝ) ^ l := by
        field_simp [hH_pos.ne']
        ring
      linarith
    exact smVD_vanDerCorput_A_process_step_algebra hC₁ hk0 hlam_pos ha_pos hH_pos (norm_nonneg _)
      hH_ge_half hH_le_Hreal hsq_S

end ProcessAAndProcessB

end AnalyticNumberTheory.ExponentialSums
