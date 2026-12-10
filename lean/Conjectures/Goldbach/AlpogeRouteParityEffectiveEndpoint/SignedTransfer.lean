import Conjectures.Goldbach.AlpogeRouteParityEffectiveEndpoint.ZetaResidue
import Conjectures.Goldbach.AlpogeRouteParityDivisorSumOneSided
import Conjectures.Goldbach.AlpogeRouteSelectorMellinConstant
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

open scoped Topology Real Complex
open Set Filter MeasureTheory Complex

noncomputable section

namespace AlpogeRouteParityEffectiveEndpointSignedTransferAux

private def sinc (u : ℝ) : ℝ :=
  if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))

private def wR (u : ℝ) : ℝ :=
  Real.exp (20 * (1 - u)) * (sinc u) ^ 2

private def wC (u : ℝ) : ℂ := ((wR u : ℝ) : ℂ)

private def WR (v : ℝ) : ℝ := ∫ u in Ioi v, wR u

private def σm (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ)⁻¹

private def fractInv (u : ℝ) : ℂ :=
  Set.indicator (Ioo (0 : ℝ) 1) (fun t => ((t⁻¹ - (⌊t⁻¹⌋₊ : ℝ) : ℝ) : ℂ)) u

private lemma sinc_eq_real_sinc (u : ℝ) : sinc u = Real.sinc (Real.pi * (u - 1)) := by
  unfold sinc
  by_cases hu : u = 1
  · subst hu; simp
  · rw [ite_eq_right hu, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu))]

private lemma continuous_wR : Continuous wR := by
  have hs : Continuous sinc := by
    rw [show sinc = fun u => Real.sinc (Real.pi * (u - 1)) from funext sinc_eq_real_sinc]
    exact Real.continuous_sinc.comp (continuous_const.mul (continuous_id.sub continuous_const))
  unfold wR
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul (hs.pow 2)

private lemma wR_nonneg (u : ℝ) : 0 ≤ wR u :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private lemma abs_sinc_le_one (u : ℝ) : |sinc u| ≤ 1 := by
  unfold sinc
  by_cases hu : u = 1
  · subst hu; simp
  · rw [ite_eq_right hu, abs_div]
    have hne : |Real.pi * (u - 1)| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu))
    exact (div_le_one (lt_of_le_of_ne (abs_nonneg _) hne.symm)).mpr (Real.abs_sin_le_abs)

private lemma wR_le_exp (u : ℝ) : wR u ≤ Real.exp 20 * Real.exp (-20 * u) := by
  unfold wR
  have hexp : Real.exp (20 * (1 - u)) = Real.exp 20 * Real.exp (-20 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hsq : (sinc u) ^ 2 ≤ 1 := by
    have := abs_sinc_le_one u
    nlinarith [abs_nonneg (sinc u), sq_abs (sinc u)]
  have hpos : 0 ≤ Real.exp 20 * Real.exp (-20 * u) := by positivity
  nlinarith

private lemma integrableOn_wR_Ioi (v : ℝ) : IntegrableOn wR (Ioi v) := by
  have hint : IntegrableOn (fun u : ℝ => Real.exp 20 * Real.exp (-20 * u)) (Ioi v) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) v).const_mul (Real.exp 20)
  refine hint.mono' continuous_wR.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (wR_nonneg u)]
  exact wR_le_exp u

private lemma WR_nonneg (v : ℝ) : 0 ≤ WR v :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => wR_nonneg u

private lemma WR_le_exp (v : ℝ) : WR v ≤ (Real.exp 20 / 20) * Real.exp (-20 * v) := by
  unfold WR
  have hint : IntegrableOn (fun u : ℝ => Real.exp 20 * Real.exp (-20 * u)) (Ioi v) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) v).const_mul (Real.exp 20)
  calc
    (∫ u in Ioi v, wR u) ≤ ∫ u in Ioi v, Real.exp 20 * Real.exp (-20 * u) :=
      setIntegral_mono_on (integrableOn_wR_Ioi v) hint measurableSet_Ioi fun u _ => wR_le_exp u
    _ = Real.exp 20 * ∫ u in Ioi v, Real.exp (-20 * u) := integral_const_mul _ _
    _ = Real.exp 20 * (-Real.exp (-20 * v) / (-20)) := by
      rw [integral_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) v]
    _ = (Real.exp 20 / 20) * Real.exp (-20 * v) := by ring

private lemma antitoneOn_WR : AntitoneOn WR (Ici (0 : ℝ)) := by
  intro v1 _ v2 _ h12
  unfold WR
  exact setIntegral_mono_set (integrableOn_wR_Ioi v1)
    (Filter.Eventually.of_forall fun u => wR_nonneg u)
    (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr (Ioi_subset_Ioi h12), measure_empty]))

private lemma WR_eq_sub_integral {v : ℝ} (hv : 0 ≤ v) :
    WR v = WR 0 - ∫ u in (0 : ℝ)..v, wR u := by
  unfold WR
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) v ∪ Ioi v := (Ioc_union_Ioi_eq_Ioi hv).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) v) (Ioi v) := Set.disjoint_left.mpr fun x hx1 hx2 =>
    not_lt_of_ge hx1.2 hx2
  have hsum : (∫ u in Ioi (0 : ℝ), wR u) =
      (∫ u in Ioc (0 : ℝ) v, wR u) + ∫ u in Ioi v, wR u := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      ((integrableOn_wR_Ioi 0).mono_set Ioc_subset_Ioi_self) (integrableOn_wR_Ioi v)]
  rw [intervalIntegral.integral_of_le hv]
  linarith

private lemma hasDerivAt_WR {v : ℝ} (hv : 0 < v) : HasDerivAt WR (-wR v) v := by
  have h0 : HasDerivAt (fun x : ℝ => WR 0 - ∫ u in (0 : ℝ)..x, wR u) (0 - wR v) v :=
    (hasDerivAt_const v (WR 0)).sub
      (intervalIntegral.integral_hasDerivAt_right (continuous_wR.intervalIntegrable 0 v)
        (continuous_wR.stronglyMeasurableAtFilter volume (𝓝 v)) continuous_wR.continuousAt)
  rw [zero_sub] at h0
  refine h0.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hv] with x hx
  exact WR_eq_sub_integral (le_of_lt hx)

private lemma continuousOn_WR_Ici : ContinuousOn WR (Ici (0 : ℝ)) := by
  have hc : Continuous (fun v : ℝ => WR 0 - ∫ u in (0 : ℝ)..v, wR u) :=
    continuous_const.sub
      (intervalIntegral.continuous_primitive (fun a b => continuous_wR.intervalIntegrable a b) 0)
  exact hc.continuousOn.congr fun v hv => WR_eq_sub_integral hv

private lemma integrableOn_WR_Ioi : IntegrableOn WR (Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun v : ℝ => (Real.exp 20 / 20) * Real.exp (-20 * v)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) 0).const_mul _
  refine hint.mono' (continuousOn_WR_Ici.mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
    (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (WR_nonneg v)]
  exact WR_le_exp v

/-! ### Vertical Bound for `riemannZeta` (copied cleanly from verified Euler-Maclaurin identity) -/

private lemma measurable_fractInv : Measurable fractInv := by
  unfold fractInv
  refine Measurable.indicator ?_ measurableSet_Ioo
  refine Complex.continuous_ofReal.measurable.comp ?_
  have hfl : Measurable (fun t : ℝ => (⌊t⁻¹⌋₊ : ℝ)) :=
    (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (Nat.measurable_floor.comp measurable_inv)
  exact measurable_inv.sub hfl

private lemma norm_fractInv_le_one (u : ℝ) : ‖fractInv u‖ ≤ 1 := by
  unfold fractInv
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hu, Complex.norm_real, Real.norm_eq_abs]
    have hu0 : 0 ≤ u⁻¹ := inv_nonneg.mpr hu.1.le
    have hlo : 0 ≤ u⁻¹ - (⌊u⁻¹⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hu0)
    have hhi : u⁻¹ - (⌊u⁻¹⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one u⁻¹]
    rw [abs_of_nonneg hlo]; exact hhi.le
  · rw [Set.indicator_of_notMem hu, norm_zero]; exact zero_le_one

private lemma differentiableAt_mellin_fractInv {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin fractInv) s := by
  refine mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := 0) zero_lt_one ?_ ?_ ?_ ?_
  · refine IntegrableOn.locallyIntegrableOn ?_
    have hdom : IntegrableOn (Set.indicator (Ioo (0 : ℝ) 1) (fun _ : ℝ => (1 : ℝ))) (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
        MeasureTheory.integrableOn_const (hs := by simp)
      have hIoo : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
      rw [integrableOn_indicator_iff hIoo.nullMeasurableSet]
      exact h1.mono_set Set.inter_subset_left
    refine hdom.mono' measurable_fractInv.aestronglyMeasurable ?_
    filter_upwards with u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]; exact norm_fractInv_le_one u
    · rw [Set.indicator_of_notMem hu]; unfold fractInv; rw [Set.indicator_of_notMem hu, norm_zero]
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h => not_lt_of_ge ht h.2
    unfold fractInv; rw [Set.indicator_of_notMem hnot, norm_zero, one_mul]; exact norm_nonneg _
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [Real.norm_eq_abs, neg_zero, Real.rpow_zero, abs_one, mul_one]
    exact norm_fractInv_le_one t
  · exact hs

private lemma norm_mellin_fractInv_le {s : ℂ} (hs : 0 < s.re) :
    ‖mellin fractInv s‖ ≤ 1 / s.re := by
  have hint_rpow : IntegrableOn (fun u : ℝ => u ^ (s.re - 1)) (Ioo (0 : ℝ) 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)).1
  have hval : (∫ u in Ioo (0 : ℝ) 1, u ^ (s.re - 1)) = 1 / s.re := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < s.re - 1)), Real.one_rpow,
      Real.zero_rpow (by linarith : s.re - 1 + 1 ≠ 0)]
    have hsub : s.re - 1 + 1 = s.re := by ring
    rw [hsub, sub_zero]
  have heq : mellin fractInv s = ∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (s - 1) * fractInv u := by
    unfold mellin
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
    calc
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • fractInv t)
          = ∫ t in Ioi (0 : ℝ), Set.indicator (Ioo (0 : ℝ) 1)
              (fun u : ℝ => (u : ℂ) ^ (s - 1) * fractInv u) t := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        by_cases h : u ∈ Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem h, smul_eq_mul]
        · rw [Set.indicator_of_notMem h]; unfold fractInv; rw [Set.indicator_of_notMem h, smul_zero]
      _ = ∫ u in Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) 1, (u : ℂ) ^ (s - 1) * fractInv u :=
        setIntegral_indicator measurableSet_Ioo
      _ = ∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (s - 1) * fractInv u := by rw [Set.inter_eq_right.mpr hsub]
  rw [heq]
  have hint : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * fractInv u) (Ioo (0 : ℝ) 1) := by
    refine hint_rpow.mono' ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ measurable_fractInv.aestronglyMeasurable
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioo
      exact (Complex.continuousAt_ofReal_cpow_const u (s - 1) (Or.inr (ne_of_gt hu.1))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, one_re]
      calc
        u ^ (s.re - 1) * ‖fractInv u‖ ≤ u ^ (s.re - 1) * 1 :=
          mul_le_mul_of_nonneg_left (norm_fractInv_le_one u) (Real.rpow_nonneg hu.1.le _)
        _ = u ^ (s.re - 1) := mul_one _
  calc
    ‖∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (s - 1) * fractInv u‖
        ≤ ∫ u in Ioo (0 : ℝ) 1, ‖(u : ℂ) ^ (s - 1) * fractInv u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioo (0 : ℝ) 1, u ^ (s.re - 1) := by
      refine setIntegral_mono_on hint.norm hint_rpow measurableSet_Ioo fun u hu => ?_
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, one_re]
      calc
        u ^ (s.re - 1) * ‖fractInv u‖ ≤ u ^ (s.re - 1) * 1 :=
          mul_le_mul_of_nonneg_left (norm_fractInv_le_one u) (Real.rpow_nonneg hu.1.le _)
        _ = u ^ (s.re - 1) := mul_one _
    _ = 1 / s.re := hval

private lemma integral_Ioi_one_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = 1 / (s - 1) := by
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := by
    have hr : IntegrableOn (fun t : ℝ => t ^ (-s.re)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one
    refine hr.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht' : (1 : ℝ) < t := ht
      exact (Complex.continuousAt_ofReal_cpow_const t (-s)
        (Or.inr (ne_of_gt (zero_lt_one.trans ht')))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), neg_re]
  have hs1 : 1 - s ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hftc : ∀ R : ℝ, 1 ≤ R →
      (∫ t in (1 : ℝ)..R, (t : ℂ) ^ (-s)) = ((R : ℂ) ^ (1 - s) - 1) / (1 - s) := by
    intro R hR
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) R,
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have hne : -s ≠ -1 := fun h => hs1 (by linear_combination h)
      simpa [show -s + 1 = 1 - s by ring] using hasDerivAt_ofReal_cpow_const' (ne_of_gt ht0) hne
    have hcont : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-s)) volume 1 R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      intro t ht
      exact (Complex.continuousAt_ofReal_cpow_const t (-s)
        (Or.inr (ne_of_gt (zero_lt_one.trans_le ht.1)))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    simp [sub_div]
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint tendsto_id
  have hlim0 : Tendsto (fun R : ℝ => (R : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun R : ℝ => R ^ (1 - s.re)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - s.re))).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _; congr 1; ring)
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hR, sub_re, one_re]
  have hlim2 : Tendsto (fun R : ℝ => ((R : ℂ) ^ (1 - s) - 1) / (1 - s)) atTop
      (𝓝 ((0 - 1) / (1 - s))) := (hlim0.sub tendsto_const_nhds).div_const (1 - s)
  have heq : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = (0 - 1) / (1 - s) :=
    tendsto_nhds_unique hlim1 (hlim2.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; exact (hftc R hR).symm))
  rw [heq]
  have hs1' : s - 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
  field_simp [hs1, hs1']; ring

private lemma riemannZeta_eq_euler_maclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + (1 - s * mellin fractInv s) := by
  have hgt1 : ∀ z : ℂ, 1 < z.re → riemannZeta z = 1 / (z - 1) + (1 - z * mellin fractInv z) := by
    intro z hz
    have hL_eq : LSeries (fun _ : ℕ => ((1 : ℝ) : ℂ)) z = riemannZeta z := by
      rw [zeta_eq_tsum_one_div_nat_cpow hz, LSeries]
      refine tsum_congr fun n => ?_
      unfold LSeries.term
      by_cases hn : n = 0
      · subst hn; simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hz)]
      · simp [hn]
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => by simp [Nat.card_Icc])
    have hLS := LSeries_eq_mul_integral_of_nonneg (fun _ : ℕ => (1 : ℝ)) zero_le_one hz hO (fun _ => zero_le_one)
    rw [hL_eq] at hLS
    have hfloor_int :
        (∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((1 : ℝ) : ℂ)) * (t : ℂ) ^ (-(z + 1))) =
        ∫ t in Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp [Nat.card_Icc]
    rw [hfloor_int] at hLS
    have hfract_eq :
        mellin fractInv z =
          ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      let g : ℝ → ℂ := Set.indicator (Ioi (1 : ℝ)) (fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ))
      have hfeq : mellin fractInv z = mellin (fun u => g u⁻¹) z := by
        unfold mellin
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu0 : 0 < u := hu
        congr 1; unfold fractInv g; dsimp only
        by_cases h : u ∈ Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((one_lt_inv₀ h.1).mpr h.2)]
        · have hinv : u⁻¹ ∉ Ioi (1 : ℝ) := fun hi => h ⟨hu0, (one_lt_inv₀ hu0).mp hi⟩
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hinv]
      rw [hfeq, mellin_comp_inv]
      unfold mellin g
      have hsub : Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun t ht => Set.mem_Ioi.mpr (zero_lt_one.trans (Set.mem_Ioi.mp ht))
      calc
        (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-z - 1) •
            (Ioi (1 : ℝ)).indicator (fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) t)
            = ∫ t in Ioi (0 : ℝ), (Ioi (1 : ℝ)).indicator
                (fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) t := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          by_cases ht : t ∈ Ioi (1 : ℝ)
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]; congr 2; ring
          · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
        _ = ∫ t in Ioi (0 : ℝ) ∩ Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) :=
          setIntegral_indicator measurableSet_Ioi
        _ = ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
          rw [Set.inter_eq_right.mpr hsub]
    have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z)) (Ioi (1 : ℝ)) := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) zero_lt_one).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
        have ht' : (1 : ℝ) < t := ht
        exact (Complex.continuousAt_ofReal_cpow_const t (-z) (Or.inr (ne_of_gt (zero_lt_one.trans ht')))).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), neg_re]
    have hint2 : IntegrableOn
        (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) (Ioi (1 : ℝ)) := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(z.re + 1) < -1) zero_lt_one).mono' ?_ ?_
      · refine AEStronglyMeasurable.mul ?_ ?_
        · exact (Complex.continuous_ofReal.measurable.comp
            (measurable_id.sub ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp Nat.measurable_floor))).aestronglyMeasurable
        · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
          have ht' : (1 : ℝ) < t := ht
          exact (Complex.continuousAt_ofReal_cpow_const t (-(z + 1))
            (Or.inr (ne_of_gt (zero_lt_one.trans ht')))).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re, add_re, one_re,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht0.le))]
        have hhi : t - (⌊t⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one t]
        calc
          (t - (⌊t⌋₊ : ℝ)) * t ^ (-(z.re + 1)) ≤ 1 * t ^ (-(z.re + 1)) :=
            mul_le_mul_of_nonneg_right hhi.le (Real.rpow_nonneg ht0.le _)
          _ = t ^ (-(z.re + 1)) := one_mul _
    have hsub_int :
        (∫ t in Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) =
        (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-z)) -
          ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans ht))
      have hpow : (t : ℂ) ^ (-z) = (t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
        conv_lhs => rw [show -z = 1 + (-(z + 1)) by ring]
        rw [cpow_add _ _ ht0, cpow_one]
      rw [hpow]; push_cast; ring
    rw [hsub_int, integral_Ioi_one_cpow_neg hz, ← hfract_eq] at hLS
    rw [hLS]
    have hz1 : z - 1 ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
    field_simp [hz1]; ring
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let P : ℂ → ℂ := fun z => (z - 1) * (riemannZeta z - 1 / (z - 1) / Gammaℝ z) + (Gammaℝ z)⁻¹
  let Q : ℂ → ℂ := fun z => z - z * (z - 1) * mellin fractInv z
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hP_eq_ne : ∀ z : ℂ, z ≠ 1 → P z = (z - 1) * riemannZeta z := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    dsimp only [P]
    rw [mul_sub, div_eq_mul_inv (1 / (z - 1)), one_div, ← mul_assoc, mul_inv_cancel₀ hz1, one_mul, sub_add_cancel]
  have hP_diff : DifferentiableOn ℂ P U := by
    intro z hz
    by_cases h1 : z = 1
    · subst h1
      exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (HurwitzZeta.differentiableAt_hurwitzZetaEven_sub_one_div 0)).add
        Complex.differentiable_Gammaℝ_inv.differentiableAt).differentiableWithinAt
    · have hne : P =ᶠ[𝓝 z] fun w => (w - 1) * riemannZeta w := by
        filter_upwards [eventually_ne_nhds h1] with w hw; exact hP_eq_ne w hw
      exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_riemannZeta h1)).congr_of_eventuallyEq hne).differentiableWithinAt
  have hQ_diff : DifferentiableOn ℂ Q U := fun z hz =>
    (differentiableAt_id.sub ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul
      (differentiableAt_mellin_fractInv hz))).differentiableWithinAt
  have hPQ_ev : P =ᶠ[𝓝 (2 : ℂ)] Q := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1 : ℝ) < (2 : ℂ).re; norm_num)
    filter_upwards [hmem] with z hz
    have hz1 : z ≠ 1 := fun h => by subst h; norm_num at hz
    rw [hP_eq_ne z hz1, hgt1 z hz]
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    dsimp only [Q]; field_simp [hz1']; ring
  have hEq := (hP_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hQ_diff.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected
    (by show (0 : ℝ) < (2 : ℂ).re; norm_num) hPQ_ev hs
  rw [hP_eq_ne s hs1] at hEq
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  dsimp only [Q] at hEq
  exact mul_left_cancel₀ hs1' (by rw [hEq]; field_simp [hs1']; ring)

private lemma norm_riemannZeta_div_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ}
    (hre : δ ≤ s.re) (him : 1 ≤ |s.im|) :
    ‖riemannZeta s / s‖ ≤ 2 + 1 / δ := by
  have hs0 : 0 < s.re := lt_of_lt_of_le hδ hre
  have hs1 : s ≠ 1 := fun h => by subst h; simp at him; linarith
  have hsn : 1 ≤ ‖s‖ := le_trans him (Complex.abs_im_le_norm s)
  have hs1n : 1 ≤ ‖s - 1‖ := by
    have h : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
    rw [sub_im, one_im, sub_zero] at h; exact le_trans him h
  rw [riemannZeta_eq_euler_maclaurin hs0 hs1, norm_div]
  have hz : ‖1 / (s - 1) + (1 - s * mellin fractInv s)‖ ≤ 2 + ‖s‖ / δ := by
    have h1 : ‖1 / (s - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]; exact div_le_one_of_le₀ hs1n (norm_nonneg _)
    have h2 : ‖s * mellin fractInv s‖ ≤ ‖s‖ * (1 / s.re) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_mellin_fractInv_le hs0) (norm_nonneg _)
    have h3 : ‖s‖ * (1 / s.re) ≤ ‖s‖ / δ := by
      have := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hδ hre) (norm_nonneg s)
      rwa [mul_one_div (‖s‖) δ] at this
    have htri1 := norm_add_le (1 / (s - 1)) (1 - s * mellin fractInv s)
    have htri2 := norm_sub_le (1 : ℂ) (s * mellin fractInv s)
    rw [norm_one] at htri2
    linarith
  calc
    ‖1 / (s - 1) + (1 - s * mellin fractInv s)‖ / ‖s‖
        ≤ (2 + ‖s‖ / δ) / ‖s‖ := div_le_div_of_nonneg_right hz (norm_nonneg _)
    _ = 2 / ‖s‖ + 1 / δ := by
      have hsn0 : ‖s‖ ≠ 0 := by linarith
      have hδ0 : δ ≠ 0 := ne_of_gt hδ
      field_simp [hsn0, hδ0]
    _ ≤ 2 + 1 / δ := by linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 2) hsn]

private lemma norm_riemannZeta_one_add_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hre : δ ≤ s.re) :
    ‖riemannZeta (1 + s)‖ ≤ ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹ := by
  have h1 : 1 < (1 + s).re := by simp; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow h1]
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ (1 + s)‖ ≤ ((n : ℝ) ^ (1 + δ))⁻¹ := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [Nat.cast_zero, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re h1), div_zero, norm_zero]
      exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        one_div, add_re, one_re]
      exact inv_anti₀ (Real.rpow_pos_of_pos hnpos _)
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  have hsum_c : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ (1 + s)‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hsum_c).trans (hsum_c.tsum_le_tsum hle hsum)

private lemma integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => Real.exp (-c * |y|)) := by
  have hpos : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).congr_fun ?_ measurableSet_Ioi
    intro y hy
    have hy' : 0 < y := hy
    dsimp only
    rw [abs_of_pos hy']
  have hneg : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Iic (0 : ℝ)) := by
    have hcomp : IntegrableOn (fun y : ℝ => Real.exp (-c * (-y))) (Iic (0 : ℝ)) := by
      have hI : IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0
      have hI' : IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Ici (0 : ℝ)) :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr hI
      have hneg_eq : (fun y : ℝ => -y) ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext y; simp
      simpa [hneg_eq] using hI'.comp_neg
    refine hcomp.congr_fun ?_ measurableSet_Iic
    intro y hy
    have hy' : y ≤ 0 := hy
    dsimp only
    rw [abs_of_nonpos hy']
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from (Iic_union_Ioi).symm]
  exact hneg.union hpos

private lemma integrable_vertical_kernel {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    Integrable (fun y : ℝ =>
      (x : ℂ) ^ ((δ : ℂ) + (y : ℂ) * I) *
        (riemannZeta ((δ : ℂ) + (y : ℂ) * I) * riemannZeta (1 + ((δ : ℂ) + (y : ℂ) * I)) /
          ((δ : ℂ) + (y : ℂ) * I)) *
        mellin wC (1 + ((δ : ℂ) + (y : ℂ) * I))) := by
  let z : ℝ → ℂ := fun y => (δ : ℂ) + (y : ℂ) * I
  let G : ℝ → ℂ := fun y =>
    (x : ℂ) ^ (z y) * (riemannZeta (z y) * riemannZeta (1 + z y) / z y) * mellin wC (1 + z y)
  have hz_cont : Continuous z := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
  have hG_cont : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hre : 0 < (z y).re := by simp [z, hδ]
    have hne0 : z y ≠ 0 := fun h => by have := congr_arg Complex.re h; simp [z] at this; linarith
    have hne1 : z y ≠ 1 := fun h => by have := congr_arg Complex.re h; simp [z] at this; linarith
    have h1ne1 : 1 + z y ≠ 1 := fun h => hne0 (by linear_combination h)
    have hd_pow : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) (z y) :=
      differentiableAt_id.const_cpow (Or.inl hx0)
    have hd_z1 : DifferentiableAt ℂ riemannZeta (z y) := differentiableAt_riemannZeta hne1
    have hd_z2 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (1 + s)) (z y) :=
      (differentiableAt_riemannZeta h1ne1).comp (z y) ((differentiableAt_const 1).add differentiableAt_id)
    have hd_m : DifferentiableAt ℂ (fun s : ℂ => mellin wC (1 + s)) (z y) := by
      have hm : DifferentiableAt ℂ (mellin wC) (1 + z y) := by
        refine mellin_differentiableAt_of_isBigO_rpow_exp (a := 20) (b := 0) (by norm_num) ?_ ?_ ?_ ?_
        · exact (Complex.continuous_ofReal.comp continuous_wR).continuousOn.locallyIntegrableOn measurableSet_Ioi
        · refine Asymptotics.IsBigO.of_bound (Real.exp 20) (Filter.Eventually.of_forall fun t => ?_)
          rw [wC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wR_nonneg t),
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact wR_le_exp t
        · refine Asymptotics.IsBigO.of_bound (Real.exp 20) ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [wC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wR_nonneg t),
            Real.norm_eq_abs, neg_zero, Real.rpow_zero, abs_one, mul_one]
          have hexp : Real.exp (-20 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.out])
          calc wR t ≤ Real.exp 20 * Real.exp (-20 * t) := wR_le_exp t
            _ ≤ Real.exp 20 * 1 := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
            _ = Real.exp 20 := mul_one _
        · simp [z]; linarith
      exact hm.comp (z y) ((differentiableAt_const 1).add differentiableAt_id)
    have hd_all : DifferentiableAt ℂ (fun s : ℂ =>
        (x : ℂ) ^ s * (riemannZeta s * riemannZeta (1 + s) / s) * mellin wC (1 + s)) (z y) :=
      (hd_pow.mul ((hd_z1.mul hd_z2).div differentiableAt_id hne0)).mul hd_m
    exact ContinuousAt.comp (g := fun s : ℂ =>
        (x : ℂ) ^ s * (riemannZeta s * riemannZeta (1 + s) / s) * mellin wC (1 + s))
      (f := z) hd_all.continuousAt hz_cont.continuousAt
  -- Bound on compact [-1, 1] and exponentially decaying outside using AlpogeRouteSelectorMellinConstant
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hG_cont.continuousOn
  have hk_pos : 0 < 20 * Real.cos (1 / 10 : ℝ) - 2 * Real.pi * Real.sin (1 / 10 : ℝ) := by
    have hcos : 1 - (1 / 10 : ℝ) ^ 2 / 2 ≤ Real.cos (1 / 10 : ℝ) := Real.one_sub_sq_div_two_le_cos
    have hsin : Real.sin (1 / 10 : ℝ) ≤ (1 / 10 : ℝ) := Real.sin_le (by norm_num)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  set k : ℝ := 20 * Real.cos (1 / 10 : ℝ) - 2 * Real.pi * Real.sin (1 / 10 : ℝ)
  set CS : ℝ := 4 * Real.exp 20 * Real.Gamma (1 + δ + 2) / k ^ (1 + δ + 2)
  set Z1 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹
  have hZ1_nn : 0 ≤ Z1 := tsum_nonneg fun n => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  set Ctail : ℝ := x ^ δ * (2 + 1 / δ) * Z1 * CS
  set B : ℝ := max (Real.exp (1 / 10 : ℝ) * max M0 0) Ctail
  have hdom : Integrable (fun y : ℝ => B * Real.exp (-(1 / 10 : ℝ) * |y|)) :=
    (integrable_exp_neg_abs (by norm_num : (0 : ℝ) < 1 / 10)).const_mul B
  refine hdom.mono' hG_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : 1 ≤ |y|
  · have hsel := Conjectures.Goldbach.AlpogeRouteSelectorMellinConstant 20 (1 / 10) (1 + δ) y
      (by norm_num) (by norm_num) (by linarith) hk_pos
    dsimp only at hsel
    have harg : (1 + z y : ℂ) = (((1 + δ : ℝ) : ℂ) + (y : ℂ) * I) := by
      simp only [z]; push_cast; ring
    have hmw : ‖mellin wC (1 + z y)‖ ≤ CS * Real.exp (-(1 / 10 : ℝ) * |y|) := by
      rw [harg]
      exact hsel
    have hxpow : ‖(x : ℂ) ^ (z y)‖ = x ^ δ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [z]
    have hz0 : ‖riemannZeta (z y) / z y‖ ≤ 2 + 1 / δ :=
      norm_riemannZeta_div_le hδ (by simp [z]) (by simpa [z] using hy)
    have hz1 : ‖riemannZeta (1 + z y)‖ ≤ Z1 :=
      norm_riemannZeta_one_add_le hδ (by simp [z])
    change ‖G y‖ ≤ B * Real.exp (-(1 / 10 : ℝ) * |y|)
    have hrew : G y = (x : ℂ) ^ (z y) * (riemannZeta (z y) / z y) * riemannZeta (1 + z y) *
        mellin wC (1 + z y) := by dsimp only [G]; ring
    rw [hrew, norm_mul, norm_mul, norm_mul, hxpow]
    have h1 : x ^ δ * ‖riemannZeta (z y) / z y‖ ≤ x ^ δ * (2 + 1 / δ) :=
      mul_le_mul_of_nonneg_left hz0 (Real.rpow_nonneg hx.le _)
    have h2 : x ^ δ * ‖riemannZeta (z y) / z y‖ * ‖riemannZeta (1 + z y)‖ ≤
        x ^ δ * (2 + 1 / δ) * Z1 :=
      mul_le_mul h1 hz1 (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hx.le _) (by positivity))
    have h3 : x ^ δ * ‖riemannZeta (z y) / z y‖ * ‖riemannZeta (1 + z y)‖ * ‖mellin wC (1 + z y)‖ ≤
        Ctail * Real.exp (-(1 / 10 : ℝ) * |y|) := by
      have h := mul_le_mul h2 hmw (norm_nonneg _)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (by positivity)) hZ1_nn)
      simpa [Ctail, mul_assoc] using h
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · push Not at hy
    have hyIcc : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy.le
    have h1 : ‖G y‖ ≤ max M0 0 := (hM0 y hyIcc).trans (le_max_left _ _)
    have hexp_ge : Real.exp (-(1 / 10 : ℝ)) ≤ Real.exp (-(1 / 10 : ℝ) * |y|) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg y])
    have h2 : max M0 0 ≤ (Real.exp (1 / 10 : ℝ) * max M0 0) * Real.exp (-(1 / 10 : ℝ) * |y|) := by
      have hmul : (Real.exp (1 / 10 : ℝ) * max M0 0) * Real.exp (-(1 / 10 : ℝ)) = max M0 0 := by
        rw [mul_comm (Real.exp (1 / 10 : ℝ)), mul_assoc, ← Real.exp_add]; simp
      calc
        max M0 0 = (Real.exp (1 / 10 : ℝ) * max M0 0) * Real.exp (-(1 / 10 : ℝ)) := hmul.symm
        _ ≤ (Real.exp (1 / 10 : ℝ) * max M0 0) * Real.exp (-(1 / 10 : ℝ) * |y|) :=
          mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end AlpogeRouteParityEffectiveEndpointSignedTransferAux

theorem Conjectures.Goldbach.AlpogeRouteParityEffectiveEndpoint.SignedTransfer.main : (∀ (a : ℕ → ℝ), a 0 = 0 → Summable (fun n => |a n|) →
  (∑' n : ℕ, a n/(n : ℝ)) = 0 →
  ∀ (x δ : ℝ) (D : ℕ), 0 < x → 0 < δ → δ ≤ 1/8 → 1 ≤ D →
  let sinc : ℝ → ℝ := fun u =>
    if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
  let w : ℝ → ℝ := fun u => Real.exp (20*(1-u))*(sinc u)^2
  let W : ℝ → ℝ := fun v => ∫ u in Set.Ioi v, w u
  let z : ℝ → ℂ := fun y => (δ : ℂ)+(y : ℂ)*Complex.I
  let H : ℂ → ℂ := fun s => ∑' n : ℕ, (a n : ℂ)*(n : ℂ)^(-s)
  let σm : ℕ → ℝ := fun n => ∑ d ∈ n.divisors, (d : ℝ)⁻¹
  let F : ℝ → ℝ := fun v => ∑' n : ℕ, σm n * W ((n : ℝ)/v)
  let J : ℂ := ((2*Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ y : ℝ, (x : ℂ)^(z y)*H (z y)*
      (riemannZeta (z y)*riemannZeta (1+z y)/(z y)) *
      mellin (fun u => (w u : ℂ)) (1+z y))
  Summable (fun n : ℕ => a n * F (x/(n : ℝ))) ∧
    J = ((∑' n : ℕ, a n * F (x/(n : ℝ)) : ℝ) : ℂ) ∧
    ‖J‖ ≤ (∑' n : ℕ, |a n|) *
      (W 0 * (∑ j ∈ Finset.Icc 1 D, (j : ℝ)⁻¹) +
        x/(D : ℝ)*(∫ y in Set.Ioi (0 : ℝ), W y))) := by
  intro a ha0 ha_abs ha_zero x δ D hx hδ hδ8 hD
  dsimp only
  let W_r : ℝ → ℝ := AlpogeRouteParityEffectiveEndpointSignedTransferAux.WR
  let w_c : ℝ → ℂ := AlpogeRouteParityEffectiveEndpointSignedTransferAux.wC
  let z : ℝ → ℂ := fun y => (δ : ℂ) + (y : ℂ) * Complex.I
  let σm : ℕ → ℝ := AlpogeRouteParityEffectiveEndpointSignedTransferAux.σm
  let F : ℝ → ℝ := fun v => ∑' n : ℕ, σm n * W_r ((n : ℝ) / v)
  let B : ℝ := ∫ y in Set.Ioi (0 : ℝ), W_r y
  let Z2 : ℝ := ∑' d : ℕ, if d = 0 then (0 : ℝ) else ((d : ℝ) ^ 2)⁻¹
  let HD : ℝ := ∑ j ∈ Finset.Icc 1 D, (j : ℝ)⁻¹
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun y _ =>
    AlpogeRouteParityEffectiveEndpointSignedTransferAux.WR_nonneg y
  have hZ2_nn : 0 ≤ Z2 := tsum_nonneg fun d => by split_ifs <;> positivity
  have h_one_sided : ∀ k : ℕ, k ≠ 0 →
      0 ≤ (x / (k : ℝ)) * Z2 * B - F (x / (k : ℝ)) ∧
      (x / (k : ℝ)) * Z2 * B - F (x / (k : ℝ)) ≤ W_r 0 * HD + x / (D : ℝ) * B := by
    intro k hk
    have hxk : 0 < x / (k : ℝ) := div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
    have hOS := Conjectures.Goldbach.AlpogeRouteParityDivisorSumOneSided W_r
      AlpogeRouteParityEffectiveEndpointSignedTransferAux.antitoneOn_WR
      (fun y _ => AlpogeRouteParityEffectiveEndpointSignedTransferAux.WR_nonneg y)
      AlpogeRouteParityEffectiveEndpointSignedTransferAux.integrableOn_WR_Ioi
      (x / (k : ℝ)) D hxk hD
    dsimp only at hOS
    have hF_eq : (∑' n : ℕ, if n = 0 then (0 : ℝ) else σm n * W_r ((n : ℝ) / (x / (k : ℝ)))) =
        F (x / (k : ℝ)) := by
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [σm, AlpogeRouteParityEffectiveEndpointSignedTransferAux.σm]
      · simp [hn]
    have hOS' :
        0 ≤ (x / (k : ℝ)) * Z2 * B -
            (∑' n : ℕ, if n = 0 then (0 : ℝ) else σm n * W_r ((n : ℝ) / (x / (k : ℝ)))) ∧
        (x / (k : ℝ)) * Z2 * B -
            (∑' n : ℕ, if n = 0 then (0 : ℝ) else σm n * W_r ((n : ℝ) / (x / (k : ℝ)))) ≤
          W_r 0 * HD + (x / (k : ℝ)) / (D : ℝ) * B := ⟨hOS.2.1, hOS.2.2⟩
    rw [hF_eq] at hOS'
    refine ⟨hOS'.1, hOS'.2.trans ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)
    have hdiv_le : (x / (k : ℝ)) / (D : ℝ) ≤ x / (D : ℝ) :=
      div_le_div_of_nonneg_right (div_le_self hx.le hk1) (Nat.cast_nonneg D)
    have hmul_le : (x / (k : ℝ)) / (D : ℝ) * B ≤ x / (D : ℝ) * B :=
      mul_le_mul_of_nonneg_right hdiv_le hB_nn
    linarith
  have hF_nn : ∀ v : ℝ, 0 ≤ F v := fun v =>
    tsum_nonneg fun n => mul_nonneg
      (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      (AlpogeRouteParityEffectiveEndpointSignedTransferAux.WR_nonneg _)
  have hsum_aF : Summable (fun k : ℕ => a k * F (x / (k : ℝ))) := by
    have hdom : Summable (fun k : ℕ => (x * Z2 * B) * |a k|) := ha_abs.mul_left (x * Z2 * B)
    refine Summable.of_norm_bounded hdom fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hk : k = 0
    · subst hk; simp [ha0]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)
      have hle : F (x / (k : ℝ)) ≤ (x / (k : ℝ)) * Z2 * B := sub_nonneg.mp (h_one_sided k hk).1
      have hle2 : (x / (k : ℝ)) * Z2 * B ≤ x * Z2 * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_self hx.le hk1) hZ2_nn) hB_nn
      rw [abs_of_nonneg (hF_nn _)]
      calc
        |a k| * F (x / (k : ℝ)) ≤ |a k| * (x * Z2 * B) :=
          mul_le_mul_of_nonneg_left (hle.trans hle2) (abs_nonneg _)
        _ = (x * Z2 * B) * |a k| := mul_comm _ _
  have hsum_adiv : Summable (fun k : ℕ => a k / (k : ℝ)) := by
    refine Summable.of_norm_bounded ha_abs fun k => ?_
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    by_cases hk : k = 0
    · subst hk; simp [ha0]
    · exact div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk))
  -- Now prove J = ((∑' k, a k * F (x / k) : ℝ) : ℂ)
  let G : ℝ → ℂ := fun y =>
    (x : ℂ) ^ (z y) * (riemannZeta (z y) * riemannZeta (1 + z y) / z y) * mellin w_c (1 + z y)
  have hG_int : Integrable G :=
    AlpogeRouteParityEffectiveEndpointSignedTransferAux.integrable_vertical_kernel hx hδ hδ8
  let T : ℕ → ℝ → ℂ := fun k y =>
    if k = 0 then 0 else ((a k : ℂ) * (k : ℂ) ^ (-(z y))) * G y
  have hT_int : ∀ k : ℕ, Integrable (T k) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [T]
    · have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have hz_cont : Continuous z := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hpow_cont : Continuous (fun y : ℝ => (k : ℂ) ^ (-(z y))) :=
        continuous_iff_continuousAt.mpr fun y =>
          ContinuousAt.comp (g := fun s : ℂ => (k : ℂ) ^ s) (f := fun t : ℝ => -(z t))
            (differentiableAt_id.const_cpow (Or.inl hk0)).continuousAt hz_cont.neg.continuousAt
      have hmeas : AEStronglyMeasurable (T k) volume := by
        have heq : T k = fun y : ℝ => ((a k : ℂ) * (k : ℂ) ^ (-(z y))) * G y :=
          funext fun y => by simp [T, hk]
        rw [heq]
        exact (continuous_const.mul hpow_cont).aestronglyMeasurable.mul hG_int.aestronglyMeasurable
      refine (hG_int.norm.const_mul |a k|).mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
      simp only [T, hk, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hkpow : ‖(k : ℂ) ^ (-(z y))‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk)]
        have hre : (-(z y)).re = -δ := by simp [z]
        rw [hre]
        exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)) (by linarith)
      calc
        |a k| * ‖(k : ℂ) ^ (-(z y))‖ * ‖G y‖ ≤ |a k| * 1 * ‖G y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkpow (abs_nonneg _)) (norm_nonneg _)
        _ = |a k| * ‖G y‖ := by ring
  have hT_lint : (∑' k : ℕ, ∫⁻ y : ℝ, ‖T k y‖ₑ) ≠ ⊤ := by
    have hle : ∀ k : ℕ, (∫⁻ y : ℝ, ‖T k y‖ₑ) ≤ ENNReal.ofReal (|a k| * ∫ y : ℝ, ‖G y‖) := by
      intro k
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hT_int k)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← integral_const_mul]
      refine integral_mono (hT_int k).norm (hG_int.norm.const_mul |a k|) fun y => ?_
      by_cases hk : k = 0
      · subst hk; simp [T, ha0]
      · simp only [T, hk, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hkpow : ‖(k : ℂ) ^ (-(z y))‖ ≤ 1 := by
          rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk)]
          have hre : (-(z y)).re = -δ := by simp [z]
          rw [hre]
          exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)) (by linarith)
        calc
          |a k| * ‖(k : ℂ) ^ (-(z y))‖ * ‖G y‖ ≤ |a k| * 1 * ‖G y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkpow (abs_nonneg _)) (norm_nonneg _)
          _ = |a k| * ‖G y‖ := by ring
    have hsum_r : Summable (fun k : ℕ => |a k| * ∫ y : ℝ, ‖G y‖) := ha_abs.mul_right _
    have htop : (∑' k : ℕ, ENNReal.ofReal (|a k| * ∫ y : ℝ, ‖G y‖)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (abs_nonneg _)
        (integral_nonneg fun y => norm_nonneg _)) hsum_r]
      exact ENNReal.ofReal_lt_top
    exact ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) htop)
  have hswap := MeasureTheory.integral_tsum (fun k => (hT_int k).aestronglyMeasurable) hT_lint
  have hT_sum_y : ∀ y : ℝ, (∑' k : ℕ, T k y) =
      (x : ℂ) ^ (z y) * (∑' k : ℕ, (a k : ℂ) * (k : ℂ) ^ (-(z y))) *
        (riemannZeta (z y) * riemannZeta (1 + z y) / z y) * mellin w_c (1 + z y) := by
    intro y
    have h1 : (∑' k : ℕ, T k y) = (∑' k : ℕ, (a k : ℂ) * (k : ℂ) ^ (-(z y))) * G y := by
      rw [← tsum_mul_right]
      refine tsum_congr fun k => ?_
      by_cases hk : k = 0
      · subst hk; simp [T, ha0]
      · simp [T, hk]
    rw [h1]; dsimp only [G]; ring
  have hterm_J : ∀ k : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y : ℝ, T k y) =
        ((a k * F (x / (k : ℝ)) : ℝ) : ℂ) -
        ((a k / (k : ℝ) : ℝ) : ℂ) * ((x : ℂ) * riemannZeta 2 * mellin w_c 2) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [T, ha0]
    · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hxk : 0 < x / (k : ℝ) := div_pos hx hkpos
      have hres := Conjectures.Goldbach.AlpogeRouteParityEffectiveEndpoint.ZetaResidue.main (x / (k : ℝ)) δ hxk hδ hδ8
      dsimp only at hres
      have hres' : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ y : ℝ, ((x / (k : ℝ) : ℝ) : ℂ) ^ (z y) *
            (riemannZeta (z y) * riemannZeta (1 + z y) / z y) * mellin w_c (1 + z y)) =
          (∑' n : ℕ, if n = 0 then (0 : ℂ) else
            (σm n : ℂ) * (∫ u in Set.Ioi ((n : ℝ) / (x / (k : ℝ))), w_c u)) -
          ((x / (k : ℝ) : ℝ) : ℂ) * riemannZeta 2 * mellin w_c 2 := hres
      have hpow_eq : ∀ y : ℝ,
          ((x / (k : ℝ) : ℝ) : ℂ) ^ (z y) = (x : ℂ) ^ (z y) * (k : ℂ) ^ (-(z y)) := by
        intro y
        have harg : (k : ℂ).arg ≠ Real.pi := by
          rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hkpos.le]
          exact Real.pi_pos.ne
        rw [div_eq_mul_inv, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hx.le (inv_nonneg.mpr hkpos.le),
          Complex.ofReal_inv, Complex.ofReal_natCast, Complex.inv_cpow_eq_ite,
          ite_eq_right harg, cpow_neg]
      have hint_eq : (∫ y : ℝ, T k y) = (a k : ℂ) *
          (∫ y : ℝ, ((x / (k : ℝ) : ℝ) : ℂ) ^ (z y) *
            (riemannZeta (z y) * riemannZeta (1 + z y) / z y) * mellin w_c (1 + z y)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [T, hk, ↓reduceIte, G]
        rw [hpow_eq y]; ring
      have hF_cast : (∑' n : ℕ, if n = 0 then (0 : ℂ) else
            (σm n : ℂ) * (∫ u in Set.Ioi ((n : ℝ) / (x / (k : ℝ))), w_c u)) =
          ((F (x / (k : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · subst hn; simp [σm, AlpogeRouteParityEffectiveEndpointSignedTransferAux.σm]
        · simp only [hn, ↓reduceIte, Complex.ofReal_mul]
          congr 1
          exact integral_ofReal
      rw [hint_eq, ← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc, hres', hF_cast]
      push_cast
      ring
  have hJ_eq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ y : ℝ, (x : ℂ) ^ (z y) * (∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-(z y))) *
        (riemannZeta (z y) * riemannZeta (1 + z y) / z y) * mellin w_c (1 + z y)) =
      ((∑' n : ℕ, a n * F (x / (n : ℝ)) : ℝ) : ℂ) := by
    have h1 : (∫ y : ℝ, (x : ℂ) ^ (z y) * (∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-(z y))) *
        (riemannZeta (z y) * riemannZeta (1 + z y) / z y) * mellin w_c (1 + z y)) =
        ∑' k : ℕ, ∫ y : ℝ, T k y := by
      rw [← hswap]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hT_sum_y y).symm)
    rw [h1, ← tsum_mul_left]
    have h2 : (∑' k : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, T k y) =
        (∑' k : ℕ, ((a k * F (x / (k : ℝ)) : ℝ) : ℂ)) -
        (∑' k : ℕ, ((a k / (k : ℝ) : ℝ) : ℂ) * ((x : ℂ) * riemannZeta 2 * mellin w_c 2)) := by
      rw [tsum_congr hterm_J]
      exact Summable.tsum_sub
        (Complex.summable_ofReal.mpr hsum_aF)
        ((Complex.summable_ofReal.mpr hsum_adiv).mul_right _)
    rw [h2, tsum_mul_right, ← Complex.ofReal_tsum (f := fun k : ℕ => a k / (k : ℝ)),
      ha_zero, Complex.ofReal_zero, zero_mul, sub_zero,
      ← Complex.ofReal_tsum (f := fun k : ℕ => a k * F (x / (k : ℝ)))]
  refine ⟨hsum_aF, hJ_eq, ?_⟩
  change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ y : ℝ, (x : ℂ) ^ (z y) * (∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-(z y))) *
        (riemannZeta (z y) * riemannZeta (1 + z y) / z y) * mellin w_c (1 + z y))‖ ≤
      (∑' n : ℕ, |a n|) * (W_r 0 * HD + x / (D : ℝ) * B)
  rw [hJ_eq, Complex.norm_real, Real.norm_eq_abs]
  have hdiff_eq : (∑' k : ℕ, a k * F (x / (k : ℝ))) =
      ∑' k : ℕ, a k * (F (x / (k : ℝ)) - (x / (k : ℝ)) * Z2 * B) := by
    have hsum2 : Summable (fun k : ℕ => a k * ((x / (k : ℝ)) * Z2 * B)) := by
      have heq : (fun k : ℕ => a k * ((x / (k : ℝ)) * Z2 * B)) =
          fun k : ℕ => (a k / (k : ℝ)) * (x * Z2 * B) := by ext k; ring
      rw [heq]; exact hsum_adiv.mul_right _
    have hzero : (∑' k : ℕ, a k * ((x / (k : ℝ)) * Z2 * B)) = 0 := by
      have heq : (fun k : ℕ => a k * ((x / (k : ℝ)) * Z2 * B)) =
          fun k : ℕ => (a k / (k : ℝ)) * (x * Z2 * B) := by ext k; ring
      rw [heq, tsum_mul_right, ha_zero, zero_mul]
    have hsub := hsum_aF.tsum_sub hsum2
    rw [hzero, sub_zero] at hsub
    rw [← hsub]
    refine tsum_congr fun k => by ring
  rw [hdiff_eq]
  have hbound_k : ∀ k : ℕ,
      ‖a k * (F (x / (k : ℝ)) - (x / (k : ℝ)) * Z2 * B)‖ ≤
        |a k| * (W_r 0 * HD + x / (D : ℝ) * B) := by
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hk : k = 0
    · subst hk; simp [ha0]
    · have h1 := (h_one_sided k hk).1
      have h2 := (h_one_sided k hk).2
      have habs : |F (x / (k : ℝ)) - (x / (k : ℝ)) * Z2 * B| ≤ W_r 0 * HD + x / (D : ℝ) * B := by
        rw [abs_sub_comm, abs_of_nonneg h1]; exact h2
      exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  have hsum_dom : Summable (fun k : ℕ => |a k| * (W_r 0 * HD + x / (D : ℝ) * B)) :=
    ha_abs.mul_right _
  have hsum_norm : Summable (fun k : ℕ => ‖a k * (F (x / (k : ℝ)) - (x / (k : ℝ)) * Z2 * B)‖) :=
    hsum_dom.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_k
  calc
    |∑' k : ℕ, a k * (F (x / (k : ℝ)) - (x / (k : ℝ)) * Z2 * B)|
        = ‖∑' k : ℕ, a k * (F (x / (k : ℝ)) - (x / (k : ℝ)) * Z2 * B)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖a k * (F (x / (k : ℝ)) - (x / (k : ℝ)) * Z2 * B)‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, |a k| * (W_r 0 * HD + x / (D : ℝ) * B) :=
      hsum_norm.tsum_le_tsum hbound_k hsum_dom
    _ = (∑' k : ℕ, |a k|) * (W_r 0 * HD + x / (D : ℝ) * B) := tsum_mul_right
