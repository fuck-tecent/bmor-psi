import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
/-
Source module: Conjectures.Goldbach.KcDeviationProgressionThreshold.FourierDiscrepancy
Published main commit: 89752ab307bd3451d71108d846c2b5a29343bb46
Original SHA256: 76cb92a46367e4aa159e6d8bb4bb1aba4ae02eb6a16d09fbc91d633dad0aee0a
Change: task-private module imports and LF delivery only. Original declarations and attribution are retained.
-/

namespace KcDeviation

open Real Complex MeasureTheory Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer
open scoped Topology Interval

noncomputable section

private def archIntegrand (a y b : ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * b * y) : ℂ) * I) / ((a : ℂ) - 2 * Real.pi * (b : ℂ) * I) ^ 2

private lemma archIntegrand_den_norm_sq (a b : ℝ) :
    ‖(a : ℂ) - 2 * Real.pi * (b : ℂ) * I‖ ^ 2 = a ^ 2 + (2 * Real.pi * b) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private lemma archIntegrand_den_ne {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (a : ℂ) - 2 * Real.pi * (b : ℂ) * I ≠ 0 := by
  intro h0
  have h1 := archIntegrand_den_norm_sq a b
  rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h1
  nlinarith [sq_nonneg (2 * Real.pi * b)]

private lemma archIntegrand_norm (a y b : ℝ) :
    ‖archIntegrand a y b‖ = 1 / (a ^ 2 + (2 * Real.pi * b) ^ 2) := by
  unfold archIntegrand
  rw [norm_div, Complex.norm_exp_ofReal_mul_I, norm_pow, archIntegrand_den_norm_sq]

private lemma archIntegrand_continuous {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Continuous (archIntegrand a y) := by
  unfold archIntegrand
  have h1 : Continuous (fun b : ℝ => Complex.exp ((↑(-2 * Real.pi * b * y) : ℂ) * I)) := by
    fun_prop
  have h2 : Continuous (fun b : ℝ => ((a : ℂ) - 2 * Real.pi * (b : ℂ) * I) ^ 2) := by
    fun_prop
  exact h1.div h2 (fun b => pow_ne_zero 2 (archIntegrand_den_ne ha b))

private lemma archIntegrand_integrable {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Integrable (archIntegrand a y) := by
  have hdom : Integrable (fun b : ℝ => (a ^ 2)⁻¹ * (1 + ((2 * Real.pi / a) * b) ^ 2)⁻¹) := by
    have hc : (2 * Real.pi / a) ≠ 0 := by positivity
    exact (integrable_inv_one_add_sq.comp_mul_left' hc).const_mul (a ^ 2)⁻¹
  refine hdom.mono' (archIntegrand_continuous ha y).aestronglyMeasurable (Filter.Eventually.of_forall fun b => ?_)
  rw [archIntegrand_norm, one_div]
  have heq : (a ^ 2)⁻¹ * (1 + ((2 * Real.pi / a) * b) ^ 2)⁻¹ = (a ^ 2 + (2 * Real.pi * b) ^ 2)⁻¹ := by
    field_simp [ha.ne']
  rw [heq]

private lemma archIntegrand_tail_Icc_bound {a y h₀ R : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hh₀ : 0 < h₀) (hR : h₀ ≤ R) :
    ‖∫ b in h₀..R, archIntegrand a y b‖ ≤
      1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) +
      1 / (4 * Real.pi ^ 3 * y * R ^ 2) +
      1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) := by
  set c : ℂ := ((↑(-2 * Real.pi * y) : ℂ) * I)
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_lt (by nlinarith [Real.pi_pos]))) I_ne_zero
  set F : ℝ → ℂ := fun b =>
    (c⁻¹ * Complex.exp ((↑(-2 * Real.pi * b * y) : ℂ) * I)) /
      ((a : ℂ) - 2 * Real.pi * (b : ℂ) * I) ^ 2
  set g : ℝ → ℂ := fun b =>
    c⁻¹ * Complex.exp ((↑(-2 * Real.pi * b * y) : ℂ) * I) *
      ((4 * (Real.pi : ℂ) * I) / ((a : ℂ) - 2 * Real.pi * (b : ℂ) * I) ^ 3)
  have hderiv : ∀ b ∈ Set.uIcc h₀ R, HasDerivAt F (archIntegrand a y b + g b) b := by
    intro b _
    have hlin : HasDerivAt (fun u : ℝ => ((↑(-2 * Real.pi * u * y) : ℂ) * I)) c b := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 b := Complex.ofRealCLM.hasDerivAt
      have h2 := h1.const_mul c
      refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv (by ring)
      simp only [c]; push_cast; ring
    have hnum : HasDerivAt (fun u : ℝ => c⁻¹ * Complex.exp ((↑(-2 * Real.pi * u * y) : ℂ) * I))
        (Complex.exp ((↑(-2 * Real.pi * b * y) : ℂ) * I)) b := by
      have := (hlin.cexp).const_mul c⁻¹
      refine this.congr_deriv ?_
      rw [← mul_assoc, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
    have hden1 : HasDerivAt (fun u : ℝ => (a : ℂ) - 2 * Real.pi * (u : ℂ) * I)
        (-2 * Real.pi * I) b := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 b := Complex.ofRealCLM.hasDerivAt
      have h2 := (hasDerivAt_const b (a : ℂ)).sub ((h1.const_mul (2 * (Real.pi : ℂ))).mul_const I)
      refine h2.congr_deriv ?_; ring
    have hden2 : HasDerivAt (fun u : ℝ => ((a : ℂ) - 2 * Real.pi * (u : ℂ) * I) ^ 2)
        (2 * ((a : ℂ) - 2 * Real.pi * (b : ℂ) * I) * (-2 * Real.pi * I)) b := by
      have := hden1.pow 2
      refine this.congr_deriv ?_; ring
    have hdiv := hnum.div hden2 (pow_ne_zero 2 (archIntegrand_den_ne ha b))
    refine hdiv.congr_deriv ?_
    set E := Complex.exp ((↑(-2 * Real.pi * b * y) : ℂ) * I)
    set D := (a : ℂ) - 2 * Real.pi * (b : ℂ) * I
    have hD : D ≠ 0 := archIntegrand_den_ne ha b
    change (E * D ^ 2 - c⁻¹ * E * (2 * D * (-2 * Real.pi * I))) / (D ^ 2) ^ 2 =
      E / D ^ 2 + c⁻¹ * E * ((4 * (Real.pi : ℂ) * I) / D ^ 3)
    field_simp [hD]
    ring
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun b : ℝ => c⁻¹ * Complex.exp ((↑(-2 * Real.pi * b * y) : ℂ) * I)) := by
      have ha1 : Continuous (fun b : ℝ => -2 * Real.pi * b * y) :=
        (continuous_const.mul continuous_id).mul continuous_const
      exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ha1).mul continuous_const))
    have hden3 : Continuous (fun b : ℝ => ((a : ℂ) - 2 * Real.pi * (b : ℂ) * I) ^ 3) :=
      (continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).pow 3
    have h2 : Continuous (fun b : ℝ => (4 * (Real.pi : ℂ) * I) / ((a : ℂ) - 2 * Real.pi * (b : ℂ) * I) ^ 3) := by
      simp_rw [div_eq_mul_inv]
      exact continuous_const.mul (hden3.inv₀ (fun b => pow_ne_zero 3 (archIntegrand_den_ne ha b)))
    exact Continuous.congr (h1.mul h2) (fun b => rfl)
  have hf_int : IntervalIntegrable (archIntegrand a y) volume h₀ R :=
    (archIntegrand_continuous ha y).intervalIntegrable h₀ R
  have hg_int : IntervalIntegrable g volume h₀ R := hg_cont.intervalIntegrable h₀ R
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_int.add hg_int)
  rw [intervalIntegral.integral_add hf_int hg_int] at hftc
  have heq : ∫ b in h₀..R, archIntegrand a y b = F R - F h₀ - ∫ b in h₀..R, g b := by
    linear_combination hftc
  rw [heq]
  have hnorm_c : ‖c‖ = 2 * Real.pi * y := by
    simp only [c]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_neg (by nlinarith [Real.pi_pos] : -2 * Real.pi * y < 0)]
    ring
  have hF_bd : ∀ b : ℝ, 0 < b → ‖F b‖ ≤ 1 / (8 * Real.pi ^ 3 * y * b ^ 2) := by
    intro b hb
    simp only [F]
    rw [norm_div, norm_mul, norm_inv, hnorm_c, Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_pow, archIntegrand_den_norm_sq, ← one_div, div_div]
    have hden_ge : (2 * Real.pi * b) ^ 2 ≤ a ^ 2 + (2 * Real.pi * b) ^ 2 := by nlinarith
    have h1 : 8 * Real.pi ^ 3 * y * b ^ 2 ≤ 2 * Real.pi * y * (a ^ 2 + (2 * Real.pi * b) ^ 2) := by
      have : 8 * Real.pi ^ 3 * y * b ^ 2 = 2 * Real.pi * y * (2 * Real.pi * b) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
    exact one_div_le_one_div_of_le (by positivity) h1
  have hg_bd : ∀ b ∈ Set.Icc h₀ R, ‖g b‖ ≤ (1 / (4 * Real.pi ^ 3 * y)) * (1 / b ^ 3) := by
    intro b hb
    have hb0 : 0 < b := lt_of_lt_of_le hh₀ hb.1
    simp only [g]
    rw [norm_mul, norm_mul, norm_inv, hnorm_c, Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_pow]
    have hden_ge : 2 * Real.pi * b ≤ ‖(a : ℂ) - 2 * Real.pi * (b : ℂ) * I‖ := by
      have hsq := archIntegrand_den_norm_sq a b
      have : (2 * Real.pi * b) ^ 2 ≤ ‖(a : ℂ) - 2 * Real.pi * (b : ℂ) * I‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg ((a : ℂ) - 2 * Real.pi * (b : ℂ) * I), show 0 ≤ 2 * Real.pi * b by positivity]
    have hpow3 : (2 * Real.pi * b) ^ 3 ≤ ‖(a : ℂ) - 2 * Real.pi * (b : ℂ) * I‖ ^ 3 :=
      pow_le_pow_left₀ (by positivity) hden_ge 3
    have hdiv : (4 * Real.pi) / ‖(a : ℂ) - 2 * Real.pi * (b : ℂ) * I‖ ^ 3 ≤
        (4 * Real.pi) / (2 * Real.pi * b) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow3
    have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr (by positivity : 0 ≤ 2 * Real.pi * y))
    refine hmul.trans_eq ?_
    field_simp [Real.pi_pos.ne', hy.ne', hb0.ne']
    ring
  have hint_g : ‖∫ b in h₀..R, g b‖ ≤ 1 / (8 * Real.pi ^ 3 * y * h₀ ^ 2) := by
    have hpow_int : IntervalIntegrable (fun b : ℝ => (1 / (4 * Real.pi ^ 3 * y)) * (1 / b ^ 3)) volume h₀ R := by
      apply ContinuousOn.intervalIntegrable_of_Icc hR
      intro b hb
      have hb0 : 0 < b := lt_of_lt_of_le hh₀ hb.1
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hb0.ne'))).continuousWithinAt
    have h1 := (intervalIntegral.norm_integral_le_integral_norm hR).trans
      (intervalIntegral.integral_mono_on hR (hg_cont.norm.intervalIntegrable h₀ R) hpow_int hg_bd)
    have hanti : ∀ b ∈ Set.uIcc h₀ R,
        HasDerivAt (fun u : ℝ => -(1 / (8 * Real.pi ^ 3 * y)) * (1 / u ^ 2))
          ((1 / (4 * Real.pi ^ 3 * y)) * (1 / b ^ 3)) b := by
      intro b hb
      rw [Set.uIcc_of_le hR] at hb
      have hb0 : 0 < b := lt_of_lt_of_le hh₀ hb.1
      have hinv : HasDerivAt (fun u : ℝ => (u ^ 2)⁻¹) (-(2 * b) / (b ^ 2) ^ 2) b :=
        ((hasDerivAt_id b).pow 2).inv (pow_ne_zero 2 hb0.ne') |>.congr_deriv (by
          simp only [id_eq, Pi.pow_apply]; ring)
      have hm := hinv.const_mul (-(1 / (8 * Real.pi ^ 3 * y)))
      refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [one_div])).congr_deriv ?_
      field_simp [Real.pi_pos.ne', hy.ne', hb0.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hpow_int] at h1
    have hneg : -(1 / (8 * Real.pi ^ 3 * y)) * (1 / R ^ 2) ≤ 0 := by
      have : 0 ≤ (1 / (8 * Real.pi ^ 3 * y)) * (1 / R ^ 2) := by positivity
      linarith
    have hpos : -(1 / (8 * Real.pi ^ 3 * y)) * (1 / h₀ ^ 2) = -(1 / (8 * Real.pi ^ 3 * y * h₀ ^ 2)) := by ring
    linarith
  have hFR := hF_bd R (lt_of_lt_of_le hh₀ hR)
  have hFh := hF_bd h₀ hh₀
  calc ‖F R - F h₀ - ∫ b in h₀..R, g b‖
      ≤ ‖F R - F h₀‖ + ‖∫ b in h₀..R, g b‖ := norm_sub_le _ _
    _ ≤ ‖F R‖ + ‖F h₀‖ + ‖∫ b in h₀..R, g b‖ := by linarith [norm_sub_le (F R) (F h₀)]
    _ ≤ 1 / (8 * Real.pi ^ 3 * y * R ^ 2) + 1 / (8 * Real.pi ^ 3 * y * h₀ ^ 2) +
          1 / (8 * Real.pi ^ 3 * y * h₀ ^ 2) := by linarith
    _ ≤ 1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) + 1 / (4 * Real.pi ^ 3 * y * R ^ 2) +
          1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) := by
        have p1 : 0 ≤ 1 / (8 * Real.pi ^ 3 * y * h₀ ^ 2) := by positivity
        have p2 : 0 ≤ 1 / (8 * Real.pi ^ 3 * y * R ^ 2) := by positivity
        linarith [show 1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) = 2 * (1 / (8 * Real.pi ^ 3 * y * h₀ ^ 2)) by ring,
          show 1 / (4 * Real.pi ^ 3 * y * R ^ 2) = 2 * (1 / (8 * Real.pi ^ 3 * y * R ^ 2)) by ring]

private lemma archIntegrand_tail_Ioi_bound {a y h₀ : ℝ} (ha : 0 < a) (hy : 0 < y) (hh₀ : 0 < h₀) :
    ‖∫ b in Set.Ioi h₀, archIntegrand a y b‖ ≤ 1 / (2 * y * h₀ ^ 2) := by
  have htend : Filter.Tendsto (fun R : ℝ => ∫ b in h₀..R, archIntegrand a y b) Filter.atTop
      (𝓝 (∫ b in Set.Ioi h₀, archIntegrand a y b)) :=
    intervalIntegral_tendsto_integral_Ioi h₀ (archIntegrand_integrable ha y).integrableOn Filter.tendsto_id
  have htend_rhs : Filter.Tendsto
      (fun R : ℝ => 1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) +
        1 / (4 * Real.pi ^ 3 * y * R ^ 2) + 1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2))
      Filter.atTop (𝓝 (1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) + 0 + 1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2))) := by
    have h0 : Filter.Tendsto (fun R : ℝ => 1 / (4 * Real.pi ^ 3 * y * R ^ 2)) Filter.atTop (𝓝 0) := by
      have hsq : Filter.Tendsto (fun R : ℝ => R ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
      have hm : Filter.Tendsto (fun R : ℝ => (4 * Real.pi ^ 3 * y) * R ^ 2) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) hsq
      exact (tendsto_inv_atTop_zero.comp hm).congr fun R => by simp [one_div]
    exact (tendsto_const_nhds.add h0).add tendsto_const_nhds
  have hlim : ‖∫ b in Set.Ioi h₀, archIntegrand a y b‖ ≤
      1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) + 0 + 1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) :=
    le_of_tendsto_of_tendsto htend.norm htend_rhs
      (Filter.eventually_atTop.mpr ⟨h₀, fun R hR => archIntegrand_tail_Icc_bound ha hy hh₀ hR⟩)
  have hpi3 : (2 : ℝ) ≤ Real.pi ^ 3 := by
    have h1 : (3 : ℝ) ^ 3 ≤ Real.pi ^ 3 := pow_le_pow_left₀ (by norm_num) (le_of_lt Real.pi_gt_three) 3
    linarith
  have hcmp : 1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) + 0 + 1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) ≤
      1 / (2 * y * h₀ ^ 2) := by
    have hsum : 1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) + 0 + 1 / (4 * Real.pi ^ 3 * y * h₀ ^ 2) =
        1 / (2 * Real.pi ^ 3 * y * h₀ ^ 2) := by ring
    rw [hsum]
    apply one_div_le_one_div_of_le (by positivity)
    have : 0 < y * h₀ ^ 2 := by positivity
    nlinarith
  exact hlim.trans hcmp

theorem truncated_archimedean_ibp {a y h : ℝ} (ha : 0 < a) (hy : 0 < y) (hh : 0 < h) :
    ‖(∫ b : ℝ in -h..h, Complex.exp ((↑(-2 * Real.pi * b * y) : ℂ) * I) /
      ((a : ℂ) - 2 * Real.pi * b * I) ^ 2) - y * Complex.exp ((-a : ℂ) * y)‖ ≤
      1 / (y * h ^ 2) := by
  change ‖(∫ b : ℝ in -h..h, archIntegrand a y b) - y * Complex.exp ((-a : ℂ) * y)‖ ≤ 1 / (y * h ^ 2)
  have hf_int := archIntegrand_integrable ha y
  have hfull : ∫ b : ℝ, archIntegrand a y b = y * Complex.exp ((-a : ℂ) * y) := archimedean_integral ha hy
  have htail_pos := archIntegrand_tail_Ioi_bound ha hy hh
  have htail_neg : ‖∫ b in Set.Iic (-h), archIntegrand a y b‖ ≤ 1 / (2 * y * h ^ 2) := by
    have hconj : ∀ b : ℝ, archIntegrand a y (-b) = starRingEnd ℂ (archIntegrand a y b) := by
      intro b
      unfold archIntegrand
      rw [map_div₀, map_pow, ← Complex.exp_conj]
      congr 1
      · congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      · congr 1
        simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        push_cast; ring
    have hchange : (∫ b in Set.Iic (-h), archIntegrand a y b) =
        ∫ b in Set.Ioi h, archIntegrand a y (-b) := by
      rw [← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self]
      have hind : (fun b : ℝ => (Set.Iic (-h)).indicator (archIntegrand a y) (-b)) =
          (Set.Ici h).indicator (fun b => archIntegrand a y (-b)) := by
        ext b
        by_cases hb : h ≤ b
        · have hb' : -b ≤ -h := by linarith
          simp [Set.indicator_of_mem, hb, hb']
        · have hb' : ¬ (-b ≤ -h) := by linarith
          simp [Set.indicator_of_notMem, hb, hb']
      rw [hind, integral_indicator measurableSet_Ici]
      exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [hchange]
    simp_rw [hconj]
    rw [integral_conj, Complex.norm_conj]
    exact htail_pos
  have hdiff : (∫ b in -h..h, archIntegrand a y b) - ∫ b : ℝ, archIntegrand a y b =
      -((∫ b in Set.Iic (-h), archIntegrand a y b) + (∫ b in Set.Ioi h, archIntegrand a y b)) := by
    rw [intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
    have hcomp := integral_add_compl (s := Set.Ioc (-h) h) measurableSet_Ioc hf_int
    have hcompl_eq : (Set.Ioc (-h) h)ᶜ = Set.Iic (-h) ∪ Set.Ioi h := compl_Ioc
    rw [hcompl_eq, setIntegral_union (Set.disjoint_left.mpr fun b hb1 hb2 => by
      simp only [Set.mem_Iic, Set.mem_Ioi] at hb1 hb2; linarith)
      measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn] at hcomp
    linear_combination hcomp
  rw [← hfull, hdiff, norm_neg]
  calc ‖(∫ b in Set.Iic (-h), archIntegrand a y b) + (∫ b in Set.Ioi h, archIntegrand a y b)‖
      ≤ ‖∫ b in Set.Iic (-h), archIntegrand a y b‖ + ‖∫ b in Set.Ioi h, archIntegrand a y b‖ := norm_add_le _ _
    _ ≤ 1 / (2 * y * h ^ 2) + 1 / (2 * y * h ^ 2) := add_le_add htail_neg htail_pos
    _ = 1 / (y * h ^ 2) := by ring


section EulerAndDiscrepancy

private lemma rpow34_times_atom_le {n p : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) :
    (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p| ≤ 4 * (p : ℝ) ^ (-(5 / 4) : ℝ) := by
  have hp₂ : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hd : 0 < (p : ℝ) - 1 := by linarith
  have he : (p : ℝ) ^ (-(5 / 4) : ℝ) = (p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_sub hp₀]
    norm_num
  rw [he, localTerm, ite_eq_right h, abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg _),
    mul_one_div, mul_div_assoc']
  apply (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hp₀)).2
  have hh : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp₂) (by linarith : 0 ≤ 3 * (p : ℝ) - 2)]
  nlinarith only [mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp₀.le (3 / 4 : ℝ))]

private lemma rpow34_times_atom_le_two {n p : ℕ} (hp : p.Prime) (h : p ∣ n) :
    (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p| ≤ 2 := by
  have hp₂ : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp₁ : 1 ≤ (p : ℝ) := by linarith
  have hd : 0 < (p : ℝ) - 1 := by linarith
  have hh : (p : ℝ) ^ (3 / 4 : ℝ) ≤ (p : ℝ) := by
    calc (p : ℝ) ^ (3 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)
      _ = (p : ℝ) := Real.rpow_one _
  rw [localTerm, ite_eq_left h, abs_of_nonneg (one_div_pos.mpr hd).le, mul_one_div]
  exact (div_le_iff₀ hd).2 (by linarith)

private lemma prime_divisor_product_rpow_le {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) {ε : ℝ} (he : 0 < ε) :
    (∏ p ∈ S, if p ∣ n then (p : ℝ) ^ ε else 1) ≤ (n : ℝ) ^ ε := by
  let D := S.filter (fun p => p ∣ n)
  have hD : D ⊆ n.primeFactors := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hS p h.1, h.2, hn.ne'⟩
  rw [← Finset.prod_filter]
  have hprod : ∀ U : Finset ℕ, (∏ p ∈ U, (p : ℝ) ^ ε) = ((∏ p ∈ U, p : ℕ) : ℝ) ^ ε := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
        Real.mul_rpow (by positivity) (by positivity)]
  rw [hprod]
  apply Real.rpow_le_rpow (by positivity) _ he.le
  exact_mod_cast Nat.le_of_dvd hn
    ((Finset.prod_dvd_prod_of_subset _ _ id hD).trans (Nat.prod_primeFactors_dvd n))

theorem weighted_euler_bound_three_quarters {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 0 < n →
      (∏ p ∈ primesThrough P, (1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p|)) ≤ C * (n : ℝ) ^ ε := by
  have htop := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htop.eventually_ge_atTop 3)
  let f := fun p : ℕ => 4 * (p : ℝ) ^ (-(5 / 4) : ℝ)
  have hf : Summable f := (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left 4
  let A := ∑' p, f p
  refine ⟨Real.exp A * 3 ^ K, by positivity, ?_⟩
  intro n P hn
  let S := primesThrough P
  have hS : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  let b := fun p : ℕ => if p < K then (3 : ℝ) else 1
  let c := fun p : ℕ => if p ∣ n then (p : ℝ) ^ ε else 1
  have fpos (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have b₁ (p : ℕ) : 1 ≤ b p := by dsimp [b]; split_ifs <;> norm_num
  have hpbound (p : ℕ) (hp : p ∈ S) :
      1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p| ≤ Real.exp (f p) * b p * c p := by
    have hexp : 1 ≤ Real.exp (f p) := Real.one_le_exp (fpos p)
    by_cases hd : p ∣ n
    · have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast (hS p hp).one_le
      have hc : 1 ≤ c p := by simpa [c, hd] using Real.one_le_rpow hp₁ he.le
      have h₃ : 1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p| ≤ 3 := by
        linarith [rpow34_times_atom_le_two (hS p hp) hd]
      apply h₃.trans
      by_cases hk : p < K
      · dsimp only [b]; rw [ite_eq_left hk]
        nlinarith only [hexp, hc, mul_le_mul hexp hc (by norm_num) (Real.exp_pos _).le]
      · have := hK p (le_of_not_gt hk)
        simp only [b, ite_eq_right hk, mul_one, c, ite_eq_left hd] at *
        exact this.trans (le_mul_of_one_le_left (by positivity) hexp)
    · rw [show c p = 1 by simp [c, hd], mul_one]
      exact ((add_le_add le_rfl (rpow34_times_atom_le (hS p hp) hd)).trans (by
        linarith only [Real.add_one_le_exp (f p)] : 1 + f p ≤ Real.exp (f p))).trans
        (le_mul_of_one_le_right (Real.exp_pos _).le (b₁ p))
  have h₁ : ∏ p ∈ S, Real.exp (f p) ≤ Real.exp A := by
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr (hf.sum_le_tsum S (fun i _ => fpos i))
  have h₂ : ∏ p ∈ S, b p ≤ (3 : ℝ) ^ K := by
    dsimp [b]
    rw [← Finset.prod_filter, Finset.prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    simpa using Finset.card_le_card (show S.filter (fun p => p < K) ⊆ range K from
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have h₃ := prime_divisor_product_rpow_le hn S hS he
  calc
    _ ≤ ∏ p ∈ S, Real.exp (f p) * b p * c p := Finset.prod_le_prod₀ (fun p _ => by positivity) hpbound
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ ≤ (Real.exp A * 3 ^ K) * (n : ℝ) ^ ε := by
      apply mul_le_mul (mul_le_mul h₁ h₂ (Finset.prod_nonneg fun p _ => (b₁ p).trans' zero_le_one)
        (Real.exp_pos _).le) h₃ _ (by positivity)
      apply Finset.prod_nonneg; intro p _; split_ifs <;> positivity

theorem weighted_singular_sum_three_quarters (n P : ℕ) :
    (∑ s ∈ (primesThrough P).powerset, (modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s|) =
      ∏ p ∈ primesThrough P, (1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p|) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp [modulusOf, localProduct]
  | insert a s ha ih =>
    have hs' := Finset.mem_powerset.mp hs
    have hh := ih (Finset.mem_powerset.mpr ((Finset.subset_insert _ _).trans hs'))
    simp only [modulusOf, localProduct, Finset.prod_insert ha, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg _), abs_mul] at *
    linear_combination ((a : ℝ) ^ (3 / 4 : ℝ) * |localTerm n a|) * hh

theorem truncated_singular_error_three_quarters {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 0 < n → 0 < P →
      |(∏ p ∈ primesThrough P, (1 + localTerm n p)) - truncatedSingular n P| ≤
        C * (n : ℝ) ^ ε / (P : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := weighted_euler_bound_three_quarters he
  refine ⟨C, hC, ?_⟩
  intro n P hn hp
  have hP0 : 0 < (P : ℝ) := Nat.cast_pos.mpr hp
  have hsp : 0 < (P : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hP0 _
  rw [Finset.prod_one_add, truncatedSingular, ← Finset.sum_sub_distrib]
  apply (le_div_iff₀' hsp).2
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hsp.le)
  rw [Finset.mul_sum]
  apply le_trans _ ((weighted_singular_sum_three_quarters n P).le.trans (hbound n P hn))
  apply Finset.sum_le_sum
  intro s _
  change (P : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s - (if modulusOf s ≤ P then localProduct n s else 0)| ≤ _
  split_ifs with h
  · simp only [sub_self, abs_zero, mul_zero]; positivity
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hP0.le (by exact_mod_cast (not_le.mp h).le) (by norm_num)) (abs_nonneg _)

theorem majorArcCoefficient_error_ibp {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : ℝ} {P n : ℕ}, 0 < X → 0 < P → 0 < n →
      ‖majorArcCoefficient X P n -
        ((truncatedSingular n P * (n * Real.exp (-(n : ℝ) / X)) : ℝ) : ℂ)‖ ≤
        (X ^ 2 / (n * (P : ℝ) ^ (3 / 4 : ℝ))) * (A * (n : ℝ) ^ ε) := by
  obtain ⟨A, hA, hweight⟩ := weighted_euler_bound_three_quarters hε
  refine ⟨A, hA, ?_⟩
  intro X P n hX hP hn
  have hPr : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let T := (primesThrough P).powerset
  let v : ℂ := ((n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ)
  let d (s : Finset ℕ) : ℂ := if modulusOf s ≤ P then
    (localProduct n s : ℂ) * (dampedArcIntegral X P (modulusOf s) n - v) else 0
  have heq : majorArcCoefficient X P n - ((truncatedSingular n P * (n * Real.exp (-(n : ℝ) / X)) : ℝ) : ℂ)
      = ∑ s ∈ T, d s := by
    unfold majorArcCoefficient truncatedSingular
    push_cast
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    by_cases h : modulusOf s ≤ P <;> simp [d, v, h, mul_sub]
  have herr (s : Finset ℕ) (hs : s ∈ T) :
      ‖d s‖ ≤ (X ^ 2 / (n * (P : ℝ) ^ (3 / 4 : ℝ))) *
        ((modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s|) := by
    have hq : 0 < modulusOf s := Finset.prod_pos fun _ hp =>
      (mem_filter.mp ((mem_powerset.mp hs) hp)).2.pos
    have hqr : 0 < (modulusOf s : ℝ) := Nat.cast_pos.mpr hq
    dsimp only [d]
    split_ifs with h
    · have hcut := truncated_archimedean_ibp (inv_pos.mpr hX) hnr (div_pos hPr (mul_pos hqr hX))
      have hv : (n : ℂ) * Complex.exp ((-(X⁻¹ : ℝ) : ℂ) * n) = v := by
        unfold v; push_cast; congr 2; ring
      simp only [Complex.ofReal_natCast] at hcut
      rw [hv] at hcut
      have hcut' : ‖dampedArcIntegral X P (modulusOf s) n - v‖ ≤
          (X ^ 2 / n) * ((modulusOf s : ℝ) / P) ^ 2 := by
        refine hcut.trans_eq ?_
        field_simp [hX.ne', hPr.ne', hqr.ne', hnr.ne']
      have hqle : (modulusOf s : ℝ) / P ≤ 1 := (div_le_one hPr).mpr (by exact_mod_cast h)
      have hpow : ((modulusOf s : ℝ) / P) ^ 2 ≤ ((modulusOf s : ℝ) / P) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hqr hPr) hqle (by norm_num)
      have hsplit : ((modulusOf s : ℝ) / P) ^ (3 / 4 : ℝ) =
          (modulusOf s : ℝ) ^ (3 / 4 : ℝ) / (P : ℝ) ^ (3 / 4 : ℝ) :=
        Real.div_rpow hqr.le hPr.le _
      have hbd : ‖dampedArcIntegral X P (modulusOf s) n - v‖ ≤
          (X ^ 2 / (n * (P : ℝ) ^ (3 / 4 : ℝ))) * (modulusOf s : ℝ) ^ (3 / 4 : ℝ) := by
        calc ‖dampedArcIntegral X P (modulusOf s) n - v‖
            ≤ (X ^ 2 / n) * ((modulusOf s : ℝ) / P) ^ 2 := hcut'
          _ ≤ (X ^ 2 / n) * ((modulusOf s : ℝ) / P) ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (X ^ 2 / (n * (P : ℝ) ^ (3 / 4 : ℝ))) * (modulusOf s : ℝ) ^ (3 / 4 : ℝ) := by
              rw [hsplit]; ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans_eq (by ring)
    · rw [norm_zero]; positivity
  rw [heq]
  apply (norm_sum_le ..).trans ((sum_le_sum herr).trans _)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show T = (primesThrough P).powerset from rfl, weighted_singular_sum_three_quarters]
  exact hweight n P hn

def primeWeight (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

def twinFactor (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def twinConst : ℝ := ∏' p : ℕ, twinFactor p

def goldbachR (n : ℕ) : ℝ := ∑ p ∈ Finset.range (n + 1), primeWeight p * primeWeight (n - p)

def singularSeriesS (n : ℕ) : ℝ :=
  2 * twinConst * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private lemma twinFactor_pos (p : ℕ) : 0 < twinFactor p := by
  unfold twinFactor
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h1
    linarith
  · norm_num

private lemma twinFactor_le_one (p : ℕ) : twinFactor p ≤ 1 := by
  unfold twinFactor
  split_ifs with h
  · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

private lemma summable_log_twinFactor : Summable (fun p : ℕ => Real.log (twinFactor p)) := by
  have hbase : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hshift : Summable (fun k : ℕ => (2 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    have h2 := (summable_nat_add_iff 2).mpr hbase
    exact (h2.mul_left 2).congr (fun k => by ring)
  have hdom : Summable (fun p : ℕ => if p < 3 then (0 : ℝ) else (2 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [← summable_nat_add_iff 3]
    refine hshift.congr fun k => ?_
    have hk : ¬ (k + 3 < 3) := by omega
    rw [ite_eq_right hk]
    congr 1; push_cast; ring
  have hnorm : Summable (fun p : ℕ => ‖Real.log (twinFactor p)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hdom
    unfold twinFactor
    by_cases h : Nat.Prime p ∧ 2 < p
    · rw [ite_eq_left h, ite_eq_right (by omega : ¬ (p < 3))]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      set x : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have hx0 : 0 < x := one_div_pos.mpr (sq_pos_of_pos (by linarith : 0 < (p : ℝ) - 1))
      have hx_le : x ≤ 1 / 4 := by
        dsimp only [x]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have h1mx_pos : 0 < 1 - x := by linarith
      have hlog_neg : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1mx_pos.le (by linarith)
      -- -log(1 - x) = log(1 / (1 - x)) ≤ 1/(1-x) - 1 = x / (1 - x) ≤ 2 x
      have hlog_ge : -2 * x ≤ Real.log (1 - x) := by
        have h1 : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
          Real.log_le_sub_one_of_pos (one_div_pos.mpr h1mx_pos)
        rw [one_div, Real.log_inv] at h1
        have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
          rw [← one_div, show 1 / (1 - x) - 1 = x / (1 - x) by field_simp [h1mx_pos.ne']; ring]
          rw [div_le_iff₀ h1mx_pos]
          nlinarith
        linarith
      rw [Real.norm_eq_abs, abs_of_nonpos hlog_neg]
      dsimp only [x] at hlog_ge ⊢
      linarith [show -2 * (1 / ((p : ℝ) - 1) ^ 2) = -(2 / ((p : ℝ) - 1) ^ 2) by ring]
    · rw [ite_eq_right h, Real.log_one, norm_zero]
      split_ifs <;> positivity
  exact hnorm.of_norm

private lemma multipliable_twinFactor : Multipliable twinFactor := by
  have h := summable_log_twinFactor.hasSum.rexp
  refine ⟨_, h.congr_fun fun p => (Real.exp_log (twinFactor_pos p)).symm⟩

private lemma twinConst_pos : 0 < twinConst := by
  have h := summable_log_twinFactor.hasSum.rexp
  have h' : HasProd twinFactor (Real.exp (∑' p : ℕ, Real.log (twinFactor p))) :=
    h.congr_fun fun p => (Real.exp_log (twinFactor_pos p)).symm
  rw [twinConst, h'.tprod_eq]
  exact Real.exp_pos _

set_option maxHeartbeats 400000 in
private lemma finite_prod_sub_tprod_twin (P : ℕ) (hP : 2 ≤ P) :
    0 ≤ (∏ p ∈ Finset.range (P + 1), twinFactor p) - twinConst ∧
    (∏ p ∈ Finset.range (P + 1), twinFactor p) - twinConst ≤ 2 / (P : ℝ) := by
  have hlog_shift : Summable (fun k : ℕ => Real.log (twinFactor (k + (P + 1)))) :=
    (summable_nat_add_iff (P + 1)).mpr summable_log_twinFactor
  have hhas_shift : HasProd (fun k : ℕ => twinFactor (k + (P + 1)))
      (Real.exp (∑' k : ℕ, Real.log (twinFactor (k + (P + 1))))) :=
    hlog_shift.hasSum.rexp.congr_fun fun k => (Real.exp_log (twinFactor_pos _)).symm
  have hlim : Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, twinFactor (k + (P + 1)))
      Filter.atTop (𝓝 (∏' k : ℕ, twinFactor (k + (P + 1)))) := by
    rw [hhas_shift.tprod_eq]
    exact hhas_shift.tendsto_prod_nat
  have htail_le : ∏' k : ℕ, twinFactor (k + (P + 1)) ≤ 1 := by
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun N => ?_)
    calc ∏ k ∈ Finset.range N, twinFactor (k + (P + 1))
        ≤ ∏ _k ∈ Finset.range N, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => (twinFactor_pos _).le) (fun _ _ => twinFactor_le_one _)
      _ = 1 := by simp
  have hsplit : twinConst = (∏ p ∈ Finset.range (P + 1), twinFactor p) *
      (∏' k : ℕ, twinFactor (k + (P + 1))) := by
    have hhas_full : HasProd twinFactor (Real.exp (∑' p : ℕ, Real.log (twinFactor p))) :=
      summable_log_twinFactor.hasSum.rexp.congr_fun fun p => (Real.exp_log (twinFactor_pos p)).symm
    rw [twinConst, hhas_full.tprod_eq, hhas_shift.tprod_eq]
    rw [← summable_log_twinFactor.sum_add_tsum_nat_add (P + 1), Real.exp_add, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun p _ => Real.exp_log (twinFactor_pos p)
  have hfin_nonneg : 0 ≤ ∏ p ∈ Finset.range (P + 1), twinFactor p :=
    Finset.prod_nonneg (fun p _ => (twinFactor_pos p).le)
  have hfin_le : ∏ p ∈ Finset.range (P + 1), twinFactor p ≤ 1 := by
    calc ∏ p ∈ Finset.range (P + 1), twinFactor p
        ≤ ∏ _p ∈ Finset.range (P + 1), (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun p _ => (twinFactor_pos p).le) (fun p _ => twinFactor_le_one p)
      _ = 1 := by simp
  constructor
  · rw [hsplit]
    nlinarith
  · have hprod_ge : ∀ N : ℕ,
        1 - (∑ k ∈ Finset.range N, (1 : ℝ) / ((k + P : ℕ) : ℝ) ^ 2) ≤
          ∏ k ∈ Finset.range N, twinFactor (k + (P + 1)) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.prod_range_succ]
        have hstep : 1 - (1 : ℝ) / ((m + P : ℕ) : ℝ) ^ 2 ≤ twinFactor (m + (P + 1)) := by
          unfold twinFactor
          split_ifs with h
          · have heq : ((m + (P + 1) : ℕ) : ℝ) - 1 = ((m + P : ℕ) : ℝ) := by push_cast; ring
            rw [heq]
          · have : 0 ≤ (1 : ℝ) / ((m + P : ℕ) : ℝ) ^ 2 := by positivity
            linarith
        have htf_nonneg : 0 ≤ twinFactor (m + (P + 1)) := (twinFactor_pos _).le
        have htf_le : twinFactor (m + (P + 1)) ≤ 1 := twinFactor_le_one _
        have hS_nonneg : 0 ≤ ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + P : ℕ) : ℝ) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        have hterm_nonneg : 0 ≤ (1 : ℝ) / ((m + P : ℕ) : ℝ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right ih htf_nonneg
        nlinarith only [hmul, hstep, htf_nonneg, htf_le, hS_nonneg, hterm_nonneg]
    have hsum_bd : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + P : ℕ) : ℝ) ^ 2 ≤ 2 / (P : ℝ) := by
      intro N
      have hterm : ∀ k ∈ Finset.range N,
          (1 : ℝ) / ((k + P : ℕ) : ℝ) ^ 2 ≤
            2 * ((1 : ℝ) / ((k + P : ℕ) : ℝ) - (1 : ℝ) / ((k + P + 1 : ℕ) : ℝ)) := by
        intro k _
        have hkp : (2 : ℝ) ≤ ((k + P : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + P)
        have h1 : 0 < ((k + P : ℕ) : ℝ) := by linarith
        have h2 : 0 < ((k + P + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hdiff : (1 : ℝ) / ((k + P : ℕ) : ℝ) - (1 : ℝ) / ((k + P + 1 : ℕ) : ℝ) =
            1 / (((k + P : ℕ) : ℝ) * ((k + P + 1 : ℕ) : ℝ)) := by
          field_simp [h1.ne', h2.ne']; push_cast; ring
        rw [hdiff]
        have hle : ((k + P + 1 : ℕ) : ℝ) ≤ 2 * ((k + P : ℕ) : ℝ) := by push_cast at hkp ⊢; linarith
        have hmul : ((k + P : ℕ) : ℝ) * ((k + P + 1 : ℕ) : ℝ) ≤ 2 * ((k + P : ℕ) : ℝ) ^ 2 := by
          nlinarith
        rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos h1 h2)]
        linarith
      calc ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + P : ℕ) : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.range N,
              2 * ((1 : ℝ) / ((k + P : ℕ) : ℝ) - (1 : ℝ) / ((k + P + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 2 * ∑ k ∈ Finset.range N,
              ((1 : ℝ) / ((k + P : ℕ) : ℝ) - (1 : ℝ) / ((k + P + 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = 2 * ((1 : ℝ) / (P : ℝ) - (1 : ℝ) / ((N + P : ℕ) : ℝ)) := by
            congr 1
            have htel := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + P : ℕ) : ℝ)) N
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htel
        _ ≤ 2 * ((1 : ℝ) / (P : ℝ)) := by
            have : 0 ≤ (1 : ℝ) / ((N + P : ℕ) : ℝ) := by positivity
            linarith
        _ = 2 / (P : ℝ) := by ring
    have htail_ge : 1 - 2 / (P : ℝ) ≤ ∏' k : ℕ, twinFactor (k + (P + 1)) :=
      ge_of_tendsto hlim (Filter.Eventually.of_forall fun N => by
        linarith [hprod_ge N, hsum_bd N])
    rw [hsplit]
    have h1 : 0 ≤ 1 - ∏' k : ℕ, twinFactor (k + (P + 1)) := by linarith
    calc (∏ p ∈ Finset.range (P + 1), twinFactor p) -
            (∏ p ∈ Finset.range (P + 1), twinFactor p) * (∏' k : ℕ, twinFactor (k + (P + 1)))
        = (∏ p ∈ Finset.range (P + 1), twinFactor p) * (1 - ∏' k : ℕ, twinFactor (k + (P + 1))) := by ring
      _ ≤ 1 * (2 / (P : ℝ)) := mul_le_mul hfin_le (by linarith) h1 zero_le_one
      _ = 2 / (P : ℝ) := one_mul _

private lemma finite_singular_prod_factorization {n P : ℕ} (hn : 0 < n) (heven : Even n) (hP : 2 ≤ P) :
    (∏ p ∈ primesThrough P, (1 + localTerm n p)) =
      2 * (∏ p ∈ Finset.range (P + 1), twinFactor p) *
        (∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ p ≤ P), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have h2dvd : 2 ∣ n := even_iff_two_dvd.mp heven
  have h2mem : 2 ∈ primesThrough P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hprod_twin : ∏ p ∈ Finset.range (P + 1), twinFactor p =
      ∏ p ∈ (primesThrough P).erase 2, twinFactor p := by
    have hsub : (primesThrough P).erase 2 ⊆ Finset.range (P + 1) :=
      (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
    rw [← Finset.prod_subset hsub]
    intro p hp hpnot
    unfold twinFactor
    rw [if_neg]
    intro ⟨hprime, hgt2⟩
    apply hpnot
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨hp, hprime⟩⟩
  rw [hprod_twin, ← Finset.mul_prod_erase _ _ h2mem]
  have h2val : 1 + localTerm n 2 = 2 := by
    unfold localTerm; rw [if_pos h2dvd]; norm_num
  rw [h2val, mul_assoc]
  congr 1
  have hset : n.primeFactors.filter (fun p => 2 < p ∧ p ≤ P) =
      ((primesThrough P).erase 2).filter (fun p => p ∣ n) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_erase, primesThrough,
      Finset.mem_range, ne_eq]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, hgt, hle⟩
      exact ⟨⟨by omega, by omega, hp⟩, hdvd⟩
    · rintro ⟨⟨hne, hlt, hp⟩, hdvd⟩
      have h2le := hp.two_le
      exact ⟨⟨hp, hdvd, hn.ne'⟩, by omega, by omega⟩
  rw [hset, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hmem := Finset.mem_erase.mp hp
  have hprime : Nat.Prime p := (Finset.mem_filter.mp hmem.2).2
  have hgt2 : 2 < p := by have := hprime.two_le; omega
  have htwin : twinFactor p = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    unfold twinFactor; rw [if_pos ⟨hprime, hgt2⟩]
  rw [htwin]
  by_cases hdvd : p ∣ n
  · rw [if_pos hdvd]
    unfold localTerm; rw [if_pos hdvd]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      linarith
    field_simp [hp1, hp2]
    ring
  · rw [if_neg hdvd, mul_one]
    unfold localTerm; rw [if_neg hdvd]
    ring

private lemma odd_prime_factor_prod_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ C * (n : ℝ) ^ ε := by
  have htop := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htop.eventually_ge_atTop 2)
  refine ⟨(2 : ℝ) ^ K, by positivity, ?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun p => 2 < p)
  have hfac : ∀ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (if p < K then (2 : ℝ) else 1) * (p : ℝ) ^ ε := by
    intro p hp
    have hgt2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have hle2 : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 2)]; linarith
    have hp1 : 1 ≤ (p : ℝ) ^ ε := Real.one_le_rpow (by linarith) hε.le
    split_ifs with hk
    · nlinarith
    · rw [one_mul]; exact hle2.trans (hK p (le_of_not_gt hk))
  calc ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ ∏ p ∈ S, (if p < K then (2 : ℝ) else 1) * (p : ℝ) ^ ε :=
        Finset.prod_le_prod₀ (fun p hp => by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 3 ≤ p)
          exact div_nonneg (by linarith) (by linarith)) hfac
    _ = (∏ p ∈ S, if p < K then (2 : ℝ) else 1) * (∏ p ∈ S, (p : ℝ) ^ ε) := Finset.prod_mul_distrib
    _ ≤ (2 : ℝ) ^ K * (n : ℝ) ^ ε := by
        apply mul_le_mul
        · rw [← Finset.prod_filter, Finset.prod_const]
          apply pow_le_pow_right₀ (by norm_num)
          simpa using Finset.card_le_card (show S.filter (fun p => p < K) ⊆ range K from
            fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        · have hS : ∀ p ∈ S, Nat.Prime p := fun p hp =>
            (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
          have hdvd : ∀ p ∈ S, p ∣ n := fun p hp =>
            (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
          have h1 := prime_divisor_product_rpow_le hn S hS hε
          refine (Finset.prod_congr rfl fun p hp => by rw [if_pos (hdvd p hp)]).symm.trans_le h1
        · exact Finset.prod_nonneg (fun _ _ => by positivity)
        · positivity

private lemma euler_tail_even_error {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 0 < n → Even n → 4 ≤ P → n ≤ P ^ 3 →
      |(∏ p ∈ primesThrough P, (1 + localTerm n p)) - singularSeriesS n| ≤
        C * (n : ℝ) ^ ε / (P : ℝ) := by
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := odd_prime_factor_prod_le hε
  refine ⟨32 * C₀, by positivity, ?_⟩
  intro n P hn heven hP hnP3
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hP4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  rw [finite_singular_prod_factorization hn heven (by omega)]
  unfold singularSeriesS
  set A₁ := ∏ p ∈ Finset.range (P + 1), twinFactor p
  set A₂ := twinConst
  set B₁ := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ p ≤ P), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  set B₂ := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hA := finite_prod_sub_tprod_twin P (by omega)
  have hA₂_le : A₂ ≤ 1 := by
    have hA₁_le : A₁ ≤ 1 := by
      calc A₁ ≤ ∏ _p ∈ Finset.range (P + 1), (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun p _ => (twinFactor_pos p).le) (fun p _ => twinFactor_le_one p)
        _ = 1 := by simp
    linarith [hA.1]
  have hA₂_nonneg : 0 ≤ A₂ := twinConst_pos.le
  -- Factor B₂ = B₁ * B_hi where B_hi has at most 2 primes > P
  let S_hi := n.primeFactors.filter (fun p => 2 < p ∧ P < p)
  have hdisj : Disjoint (n.primeFactors.filter (fun p => 2 < p ∧ p ≤ P)) S_hi :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hunion : n.primeFactors.filter (fun p => 2 < p ∧ p ≤ P) ∪ S_hi =
      n.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, S_hi]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hle : p ≤ P
      · exact Or.inl ⟨h1, h2, hle⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
  have hB₂_eq : B₂ = B₁ * ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    dsimp only [B₁, B₂]; rw [← Finset.prod_union hdisj, hunion]
  have hB₁_nonneg : 0 ≤ B₁ := Finset.prod_nonneg fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2.1; omega : 3 ≤ p)
    exact div_nonneg (by linarith) (by linarith)
  have hB₁_le_B₂ : B₁ ≤ B₂ := by
    rw [hB₂_eq]
    have hge1 : 1 ≤ ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      calc (1 : ℝ) = ∏ _p ∈ S_hi, (1 : ℝ) := by simp
        _ ≤ ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2.1; omega : 3 ≤ p)
            exact (one_le_div (by linarith : (0 : ℝ) < (p : ℝ) - 2)).mpr (by linarith)
    nlinarith
  have hcard_hi : S_hi.card ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    have hprod_ge : (P + 1) ^ S_hi.card ≤ ∏ p ∈ S_hi, p := by
      calc (P + 1) ^ S_hi.card = ∏ _p ∈ S_hi, (P + 1) := by simp
        _ ≤ ∏ p ∈ S_hi, p := Finset.prod_le_prod' fun p hp => by
            have := (Finset.mem_filter.mp hp).2.2; omega
    have hprod_le_n : (∏ p ∈ S_hi, p) ≤ n :=
      Nat.le_of_dvd hn ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n))
    have h3 : (P + 1) ^ 3 ≤ (P + 1) ^ S_hi.card := Nat.pow_le_pow_right (by omega) hgt
    have h4 : P ^ 3 < (P + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  have hhi_le : (∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 1 + 8 / (P : ℝ) := by
    have hfac : ∀ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 1 + 2 / (P : ℝ) := by
      intro p hp
      have hpP : (P : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
      have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      rw [show ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) by field_simp [hp2.ne']; ring]
      have hsub : (P : ℝ) / 2 ≤ (p : ℝ) - 2 := by linarith
      have : 1 / ((p : ℝ) - 2) ≤ 2 / (P : ℝ) := by
        rw [div_le_div_iff₀ hp2 hP0]; linarith
      linarith
    have h1 : (∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (1 + 2 / (P : ℝ)) ^ S_hi.card := by
      calc _ ≤ ∏ _p ∈ S_hi, (1 + 2 / (P : ℝ)) :=
            Finset.prod_le_prod₀ (fun p hp => by
              have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2.1; omega : 3 ≤ p)
              exact div_nonneg (by linarith) (by linarith)) hfac
        _ = (1 + 2 / (P : ℝ)) ^ S_hi.card := by simp
    have h2 : (1 + 2 / (P : ℝ)) ^ S_hi.card ≤ (1 + 2 / (P : ℝ)) ^ 2 := by
      have h1le : 1 ≤ 1 + 2 / (P : ℝ) := by
        have : 0 ≤ 2 / (P : ℝ) := by positivity
        linarith
      exact pow_le_pow_right₀ h1le hcard_hi
    have h3 : (1 + 2 / (P : ℝ)) ^ 2 ≤ 1 + 8 / (P : ℝ) := by
      have hsq : (2 / (P : ℝ)) ^ 2 ≤ 4 / (P : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hP0) hP0]
        nlinarith
      have hexp : (1 + 2 / (P : ℝ)) ^ 2 = 1 + 4 / (P : ℝ) + (2 / (P : ℝ)) ^ 2 := by ring
      have h8 : 4 / (P : ℝ) + 4 / (P : ℝ) = 8 / (P : ℝ) := by ring
      linarith
    exact h1.trans (h2.trans h3)
  have hhi_ge : 1 ≤ ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    calc (1 : ℝ) = ∏ _p ∈ S_hi, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2.1; omega : 3 ≤ p)
          exact (one_le_div (by linarith : (0 : ℝ) < (p : ℝ) - 2)).mpr (by linarith)
  have hB_diff : |B₁ - B₂| ≤ B₁ * (8 / (P : ℝ)) := by
    rw [hB₂_eq, show B₁ - B₁ * ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) =
      -(B₁ * ((∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hB₁_nonneg (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hB₁_nonneg
  have hB₂_bd : B₂ ≤ C₀ * (n : ℝ) ^ ε := hC₀_bd n hn
  have hB₁_bd : B₁ ≤ C₀ * (n : ℝ) ^ ε := hB₁_le_B₂.trans hB₂_bd
  have hsplit_diff : 2 * A₁ * B₁ - 2 * A₂ * B₂ = 2 * (A₁ - A₂) * B₁ + 2 * A₂ * (B₁ - B₂) := by ring
  rw [hsplit_diff]
  calc |2 * (A₁ - A₂) * B₁ + 2 * A₂ * (B₁ - B₂)|
      ≤ |2 * (A₁ - A₂) * B₁| + |2 * A₂ * (B₁ - B₂)| := abs_add_le _ _
    _ = 2 * (A₁ - A₂) * B₁ + 2 * A₂ * |B₁ - B₂| := by
        rw [abs_of_nonneg (by nlinarith [hA.1, hB₁_nonneg]), abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ 2 * A₂)]
    _ ≤ 2 * (2 / (P : ℝ)) * (C₀ * (n : ℝ) ^ ε) + 2 * 1 * ((C₀ * (n : ℝ) ^ ε) * (8 / (P : ℝ))) := by
        have h1 : 2 * (A₁ - A₂) * B₁ ≤ 2 * (2 / (P : ℝ)) * (C₀ * (n : ℝ) ^ ε) := by
          have := mul_le_mul hA.2 hB₁_bd hB₁_nonneg (by positivity : (0 : ℝ) ≤ 2 / (P : ℝ))
          linarith
        have h2 : 2 * A₂ * |B₁ - B₂| ≤ 2 * 1 * ((C₀ * (n : ℝ) ^ ε) * (8 / (P : ℝ))) := by
          have hb : |B₁ - B₂| ≤ (C₀ * (n : ℝ) ^ ε) * (8 / (P : ℝ)) :=
            hB_diff.trans (mul_le_mul_of_nonneg_right hB₁_bd (by positivity))
          have := mul_le_mul hA₂_le hb (abs_nonneg _) zero_le_one
          linarith
        linarith
    _ = 20 * C₀ * (n : ℝ) ^ ε / (P : ℝ) := by ring
    _ ≤ 32 * C₀ * (n : ℝ) ^ ε / (P : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP0.le
        have : 0 ≤ C₀ * (n : ℝ) ^ ε := by positivity
        linarith

private lemma mangoldt_sub_primeWeight_sum (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), |vonMangoldt k - primeWeight k| ≤
      ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  let bad := (Finset.range (n + 1)).filter (fun k => ¬ Nat.Prime k ∧ IsPrimePow k)
  have hsum_eq : ∑ k ∈ Finset.range (n + 1), |vonMangoldt k - primeWeight k| =
      ∑ k ∈ bad, vonMangoldt k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hp : Nat.Prime k
    · have hnot : ¬ (¬ Nat.Prime k ∧ IsPrimePow k) := fun h => h.1 hp
      rw [primeWeight, ite_eq_left hp, vonMangoldt_apply_prime hp, sub_self, abs_zero, ite_eq_right hnot]
    · rw [primeWeight, ite_eq_right hp, sub_zero, abs_of_nonneg vonMangoldt_nonneg]
      by_cases hpp : IsPrimePow k
      · rw [ite_eq_left ⟨hp, hpp⟩]
      · have hnot : ¬ (¬ Nat.Prime k ∧ IsPrimePow k) := fun h => hpp h.2
        rw [ite_eq_right hnot, vonMangoldt_eq_zero_iff.mpr hpp]
  rw [hsum_eq]
  have hterm : ∀ k ∈ bad, vonMangoldt k ≤ Real.log (n : ℝ) := by
    intro k hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    exact (vonMangoldt_le_log (n := k)).trans (by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [hlogn]
      · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (by exact_mod_cast hle))
  have hcard : bad.card ≤ (Nat.sqrt n + 1) * (Nat.log 2 n + 1) := by
    have hsub : bad ⊆ ((Finset.range (Nat.sqrt n + 1)) ×ˢ (Finset.range (Nat.log 2 n + 1))).image
        (fun pe => pe.1 ^ pe.2) := by
      intro k hk
      have hmem := Finset.mem_filter.mp hk
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
      obtain ⟨p, e, hp_prime, he_pos, rfl⟩ := (isPrimePow_nat_iff k).mp hmem.2.2
      have he2 : 2 ≤ e := by
        by_contra hlt
        have he1 : e = 1 := by omega
        subst he1
        exact hmem.2.1 (by simpa using hp_prime)
      have hp_le : p ≤ Nat.sqrt n := by
        rw [Nat.le_sqrt]
        exact (Nat.pow_le_pow_right hp_prime.pos he2).trans hkle |>.trans_eq' (by ring)
      have he_le : e ≤ Nat.log 2 n := by
        have h2e : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp_prime.two_le e
        exact Nat.le_log_of_pow_le (by norm_num) (h2e.trans hkle)
      exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩
    calc bad.card
        ≤ (((Finset.range (Nat.sqrt n + 1)) ×ˢ (Finset.range (Nat.log 2 n + 1))).image
            (fun pe => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
      _ ≤ ((Finset.range (Nat.sqrt n + 1)) ×ˢ (Finset.range (Nat.log 2 n + 1))).card :=
          Finset.card_image_le
      _ = (Nat.sqrt n + 1) * (Nat.log 2 n + 1) := by simp
  calc ∑ k ∈ bad, vonMangoldt k
      ≤ ∑ _k ∈ bad, Real.log (n : ℝ) := Finset.sum_le_sum hterm
    _ = (bad.card : ℝ) * Real.log (n : ℝ) := by simp
    _ ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
        have hcard' : (bad.card : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcard' hlogn

theorem prime_power_conv_error (n : ℕ) (hn : 2 ≤ n) :
    |mangoldtConvolution n - goldbachR n| ≤
      2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  unfold mangoldtConvolution goldbachR
  rw [← Finset.sum_sub_distrib]
  have hrew : ∀ k ∈ Finset.range (n + 1),
      vonMangoldt k * vonMangoldt (n - k) - primeWeight k * primeWeight (n - k) =
        (vonMangoldt k - primeWeight k) * vonMangoldt (n - k) +
          primeWeight k * (vonMangoldt (n - k) - primeWeight (n - k)) := by
    intro k _; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
  have hle_log_v : ∀ m ≤ n, vonMangoldt m ≤ Real.log (n : ℝ) := fun m hm =>
    (vonMangoldt_le_log (n := m)).trans (by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [hlogn]
      · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) (by exact_mod_cast hm))
  have hle_log_w : ∀ m ≤ n, primeWeight m ≤ Real.log (n : ℝ) := fun m hm => by
    unfold primeWeight
    split_ifs with hp
    · exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hm)
    · exact hlogn
  have hw_nonneg : ∀ m, 0 ≤ primeWeight m := fun m => by
    unfold primeWeight
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have h1 : |∑ k ∈ Finset.range (n + 1), (vonMangoldt k - primeWeight k) * vonMangoldt (n - k)| ≤
      (∑ k ∈ Finset.range (n + 1), |vonMangoldt k - primeWeight k|) * Real.log (n : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.range (n + 1), |(vonMangoldt k - primeWeight k) * vonMangoldt (n - k)| :=
          Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ k ∈ Finset.range (n + 1), |vonMangoldt k - primeWeight k| * Real.log (n : ℝ) := by
          apply Finset.sum_le_sum; intro k _
          rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
          exact mul_le_mul_of_nonneg_left (hle_log_v (n - k) (Nat.sub_le n k)) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]
  have h2 : |∑ k ∈ Finset.range (n + 1), primeWeight k * (vonMangoldt (n - k) - primeWeight (n - k))| ≤
      (∑ k ∈ Finset.range (n + 1), |vonMangoldt k - primeWeight k|) * Real.log (n : ℝ) := by
    have hrev : ∑ k ∈ Finset.range (n + 1), |vonMangoldt (n - k) - primeWeight (n - k)| =
        ∑ k ∈ Finset.range (n + 1), |vonMangoldt k - primeWeight k| :=
      Finset.sum_range_reflect (fun k => |vonMangoldt k - primeWeight k|) (n + 1)
    calc _ ≤ ∑ k ∈ Finset.range (n + 1), |primeWeight k * (vonMangoldt (n - k) - primeWeight (n - k))| :=
          Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ k ∈ Finset.range (n + 1), Real.log (n : ℝ) * |vonMangoldt (n - k) - primeWeight (n - k)| := by
          apply Finset.sum_le_sum; intro k hk
          rw [abs_mul, abs_of_nonneg (hw_nonneg k)]
          exact mul_le_mul_of_nonneg_right (hle_log_w k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (abs_nonneg _)
      _ = Real.log (n : ℝ) * ∑ k ∈ Finset.range (n + 1), |vonMangoldt (n - k) - primeWeight (n - k)| := by
          rw [← Finset.mul_sum]
      _ = (∑ k ∈ Finset.range (n + 1), |vonMangoldt k - primeWeight k|) * Real.log (n : ℝ) := by
          rw [hrev, mul_comm]
  have hsum := mangoldt_sub_primeWeight_sum n hn
  calc |∑ k ∈ Finset.range (n + 1), (vonMangoldt k - primeWeight k) * vonMangoldt (n - k) +
          ∑ k ∈ Finset.range (n + 1), primeWeight k * (vonMangoldt (n - k) - primeWeight (n - k))|
      ≤ _ := abs_add_le _ _
    _ ≤ 2 * ((∑ k ∈ Finset.range (n + 1), |vonMangoldt k - primeWeight k|) * Real.log (n : ℝ)) := by linarith
    _ ≤ 2 * ((((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hsum hlogn
        linarith
    _ = 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring

set_option maxHeartbeats 600000 in
/-- Master Fourier discrepancy bound on even `n ∈ [N, 2N]` for `Q = ⌊√(N/3)⌋`. -/
theorem fourier_discrepancy_even :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (n : ℕ), 3000 ≤ N → N ≤ (n : ℝ) → (n : ℝ) ≤ 2 * N → Even n →
      let Q := Nat.floor (Real.sqrt (N / 3))
      ‖fourierCoeff (fun x => (positiveFrequencySeries (mangoldtWeight N) x) ^ 2 - (arcModel N Q Q (majorProfile N) x) ^ 2) (n : ℤ) -
        (((goldbachR n - (n : ℝ) * singularSeriesS n) * Real.exp (-(n : ℝ) / N) : ℝ) : ℂ)‖ ≤
        C * N ^ (11 / 16 : ℝ) := by
  obtain ⟨A₁, hA₁, hmaj⟩ := majorArcCoefficient_error_ibp (by norm_num : (0 : ℝ) < 1 / 32)
  obtain ⟨A₂, hA₂, htrunc⟩ := truncated_singular_error_three_quarters (by norm_num : (0 : ℝ) < 1 / 32)
  obtain ⟨A₃, hA₃, heuler⟩ := euler_tail_even_error (by norm_num : (0 : ℝ) < 1 / 32)
  refine ⟨500000 * (A₁ + A₂ + A₃ + 1), by positivity, ?_⟩
  intro N n hN hNle hnle heven Q
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsq_ge : 31 ≤ Real.sqrt (N / 3) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hQ_ge31 : 31 ≤ Q := Nat.le_floor hsq_ge
  have hQ_pos : 0 < Q := by omega
  have hQr : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (N / 3) := Nat.floor_le (Real.sqrt_nonneg _)
  have hQ_ge_half : Real.sqrt (N / 3) / 2 ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (N / 3))
    linarith
  have hQ_ge_c : (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) ≤ (Q : ℝ) := by
    have h1 : (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) ≤ Real.sqrt (N / 3) / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by linarith)]
      have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hdiv : Real.sqrt N / 2 ≤ Real.sqrt N / Real.sqrt 3 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg N) (Real.sqrt_pos.mpr (by norm_num)) hsq3
      linarith
    exact h1.trans hQ_ge_half
  have h2QQ : 2 * (Q : ℝ) * (Q : ℝ) < N := by
    have hsq : (Q : ℝ) ^ 2 ≤ N / 3 := by
      calc (Q : ℝ) ^ 2 ≤ (Real.sqrt (N / 3)) ^ 2 := pow_le_pow_left₀ hQr.le hQ_le 2
        _ = N / 3 := Real.sq_sqrt (by linarith)
    nlinarith
  have hn_le_Q3 : n ≤ Q ^ 3 := by
    have h1 : 2 * N ≤ (Q : ℝ) ^ 3 := by
      have hQ31 : (31 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge31
      have hQ2 : N / 12 ≤ (Q : ℝ) ^ 2 := by
        calc N / 12 = (Real.sqrt (N / 3) / 2) ^ 2 := by
              rw [div_pow, Real.sq_sqrt (by linarith)]; ring
          _ ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_ge_half 2
      nlinarith
    have h2 : (n : ℝ) ≤ ((Q ^ 3 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  -- Fourier coefficient of J^2 - F^2
  have hW_cont : ∀ q : ℕ, Continuous (majorProfile N q) := fun q => by
    have hden_ne : ∀ b : ℝ, ((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I ≠ 0 :=
      archIntegrand_den_ne (inv_pos.mpr hN0)
    have hden_cont : Continuous (fun b : ℝ => ((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I) :=
      continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have h1 : Continuous (fun b : ℝ => (majorProfile N q 0 * (N⁻¹ : ℂ)) * (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I)⁻¹) :=
      continuous_const.mul (hden_cont.inv₀ hden_ne)
    exact h1.congr fun b => by
      simp only [majorProfile, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, div_eq_mul_inv]
      have hNne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0.ne'
      push_cast; field_simp [hNne]
  have hfc_sub :
      fourierCoeff (fun x => (positiveFrequencySeries (mangoldtWeight N) x) ^ 2 - (arcModel N Q Q (majorProfile N) x) ^ 2) (n : ℤ) =
        ((mangoldtConvolution n * Real.exp (-(n : ℝ) / N) : ℝ) : ℂ) - majorArcCoefficient N Q n := by
    have hJ_cont : Continuous (positiveFrequencySeries (mangoldtWeight N)) := by
      unfold positiveFrequencySeries
      exact continuous_tsum (fun k => continuous_const.mul (fourier (k : ℤ)).continuous)
        (mangoldtWeight_summable hN1) (fun k x => by
          rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one])
    have hJ_int : Integrable (fun x : AddCircle (1 : ℝ) => (positiveFrequencySeries (mangoldtWeight N) x) ^ 2)
        AddCircle.haarAddCircle :=
      (hJ_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF_int : Integrable (fun x : AddCircle (1 : ℝ) => (arcModel N Q Q (majorProfile N) x) ^ 2)
        AddCircle.haarAddCircle := by
      have hm := arcModel_memLp N Q Q (majorProfile N) hW_cont 2
      exact (hm.integrable_mul hm).congr (Filter.Eventually.of_forall fun x => by simp [sq])
    have hsub_fc :
        fourierCoeff (fun x => (positiveFrequencySeries (mangoldtWeight N) x) ^ 2 - (arcModel N Q Q (majorProfile N) x) ^ 2) (n : ℤ) =
          fourierCoeff (fun x => (positiveFrequencySeries (mangoldtWeight N) x) ^ 2) (n : ℤ) -
            fourierCoeff (fun x => (arcModel N Q Q (majorProfile N) x) ^ 2) (n : ℤ) := by
      simp only [fourierCoeff, smul_sub]
      rw [integral_sub]
      · exact hJ_int.bdd_mul (fourier (-(n : ℤ))).continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by rw [fourier_apply, Circle.norm_coe])
      · exact hF_int.bdd_mul (fourier (-(n : ℤ))).continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by rw [fourier_apply, Circle.norm_coe])
    rw [hsub_fc, mangoldt_series_coefficient hN1 n,
      arcModel_coeff_eq_majorArcCoefficient Q n hN0 h2QQ hW_cont]
    unfold mangoldtConvolution
    push_cast
    ring
  rw [hfc_sub]
  -- Split into 4 error terms
  set E := Real.exp (-(n : ℝ) / N)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hN0.le)
  set P1 : ℂ := (((mangoldtConvolution n - goldbachR n) * E : ℝ) : ℂ)
  set P2 : ℂ := ((truncatedSingular n Q * ((n : ℝ) * E) : ℝ) : ℂ) - majorArcCoefficient N Q n
  set P3 : ℂ := ((((∏ p ∈ primesThrough Q, (1 + localTerm n p)) - truncatedSingular n Q) * ((n : ℝ) * E) : ℝ) : ℂ)
  set P4 : ℂ := (((singularSeriesS n - ∏ p ∈ primesThrough Q, (1 + localTerm n p)) * ((n : ℝ) * E) : ℝ) : ℂ)
  have hsplit :
      ((mangoldtConvolution n * E : ℝ) : ℂ) - majorArcCoefficient N Q n -
        (((goldbachR n - (n : ℝ) * singularSeriesS n) * E : ℝ) : ℂ) = P1 + P2 + P3 + P4 := by
    simp only [P1, P2, P3, P4]
    push_cast
    ring
  rw [hsplit]
  have hQ34 : (1 / 4 : ℝ) * N ^ (3 / 8 : ℝ) ≤ (Q : ℝ) ^ (3 / 4 : ℝ) := by
    calc (1 / 4 : ℝ) * N ^ (3 / 8 : ℝ)
        ≤ ((1 / 4 : ℝ) ^ (3 / 4 : ℝ)) * N ^ (3 / 8 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
            have h14 : (1 / 4 : ℝ) ^ (1 : ℝ) ≤ (1 / 4 : ℝ) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
            simpa using h14
      _ = ((1 / 4 : ℝ) * N ^ (1 / 2 : ℝ)) ^ (3 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le]
            norm_num
      _ ≤ (Q : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hQ_ge_c (by norm_num)
  have hn32 : (n : ℝ) ^ (1 / 32 : ℝ) ≤ 2 * N ^ (1 / 32 : ℝ) := by
    calc (n : ℝ) ^ (1 / 32 : ℝ)
        ≤ (2 * N) ^ (1 / 32 : ℝ) := Real.rpow_le_rpow hnr.le hnle (by norm_num)
      _ = (2 : ℝ) ^ (1 / 32 : ℝ) * N ^ (1 / 32 : ℝ) := Real.mul_rpow (by norm_num) hN0.le
      _ ≤ 2 * N ^ (1 / 32 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
          calc (2 : ℝ) ^ (1 / 32 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hN_pow_cmp : N ^ (21 / 32 : ℝ) ≤ N ^ (11 / 16 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hP2_bd : ‖P2‖ ≤ 8 * A₁ * N ^ (11 / 16 : ℝ) := by
    have h := hmaj hN0 hQ_pos hn_pos
    rw [show P2 = -(majorArcCoefficient N Q n - ((truncatedSingular n Q * ((n : ℝ) * E) : ℝ) : ℂ)) by
      dsimp only [P2]; ring, norm_neg]
    refine h.trans ?_
    have hdiv_le : N ^ 2 / ((n : ℝ) * (Q : ℝ) ^ (3 / 4 : ℝ)) ≤ 4 * N ^ (5 / 8 : ℝ) := by
      have hden_ge : N * ((1 / 4 : ℝ) * N ^ (3 / 8 : ℝ)) ≤ (n : ℝ) * (Q : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul hNle hQ34 (by positivity) hnr.le
      have hstep : N ^ 2 / ((n : ℝ) * (Q : ℝ) ^ (3 / 4 : ℝ)) ≤ N ^ 2 / (N * ((1 / 4 : ℝ) * N ^ (3 / 8 : ℝ))) :=
        div_le_div_of_nonneg_left (sq_nonneg N) (by positivity) hden_ge
      refine hstep.trans_eq ?_
      have hN1_eq : N ^ 2 / (N * ((1 / 4 : ℝ) * N ^ (3 / 8 : ℝ))) = 4 * (N ^ (1 : ℝ) / N ^ (3 / 8 : ℝ)) := by
        rw [Real.rpow_one]; field_simp [hN0.ne']
      rw [hN1_eq, ← Real.rpow_sub hN0]; norm_num
    calc (N ^ 2 / ((n : ℝ) * (Q : ℝ) ^ (3 / 4 : ℝ))) * (A₁ * (n : ℝ) ^ (1 / 32 : ℝ))
        ≤ (4 * N ^ (5 / 8 : ℝ)) * (A₁ * (2 * N ^ (1 / 32 : ℝ))) :=
          mul_le_mul hdiv_le (mul_le_mul_of_nonneg_left hn32 hA₁.le) (by positivity) (by positivity)
      _ = 8 * A₁ * (N ^ (5 / 8 : ℝ) * N ^ (1 / 32 : ℝ)) := by ring
      _ = 8 * A₁ * N ^ (21 / 32 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
      _ ≤ 8 * A₁ * N ^ (11 / 16 : ℝ) := mul_le_mul_of_nonneg_left hN_pow_cmp (by positivity)
  have hP3_bd : ‖P3‖ ≤ 16 * A₂ * N ^ (11 / 16 : ℝ) := by
    dsimp only [P3]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * E)]
    have h := htrunc n Q hn_pos hQ_pos
    have hne : (n : ℝ) * E ≤ 2 * N := by nlinarith
    have hdiv : A₂ * (n : ℝ) ^ (1 / 32 : ℝ) / (Q : ℝ) ^ (3 / 4 : ℝ) ≤
        8 * A₂ * N ^ (1 / 32 : ℝ) / N ^ (3 / 8 : ℝ) := by
      calc A₂ * (n : ℝ) ^ (1 / 32 : ℝ) / (Q : ℝ) ^ (3 / 4 : ℝ)
          ≤ A₂ * (2 * N ^ (1 / 32 : ℝ)) / ((1 / 4 : ℝ) * N ^ (3 / 8 : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn32 hA₂.le) (by positivity) hQ34
        _ = 8 * A₂ * N ^ (1 / 32 : ℝ) / N ^ (3 / 8 : ℝ) := by ring
    calc |(∏ p ∈ primesThrough Q, (1 + localTerm n p)) - truncatedSingular n Q| * ((n : ℝ) * E)
        ≤ (8 * A₂ * N ^ (1 / 32 : ℝ) / N ^ (3 / 8 : ℝ)) * (2 * N) :=
          mul_le_mul (h.trans hdiv) hne (by positivity) (by positivity)
      _ = 16 * A₂ * (N ^ (1 / 32 : ℝ) * N ^ (1 : ℝ) / N ^ (3 / 8 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 16 * A₂ * N ^ (21 / 32 : ℝ) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_sub hN0]; norm_num
      _ ≤ 16 * A₂ * N ^ (11 / 16 : ℝ) := mul_le_mul_of_nonneg_left hN_pow_cmp (by positivity)
  have hP4_bd : ‖P4‖ ≤ 16 * A₃ * N ^ (11 / 16 : ℝ) := by
    dsimp only [P4]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * E), abs_sub_comm]
    have h := heuler n Q hn_pos heven (by omega) hn_le_Q3
    have hne : (n : ℝ) * E ≤ 2 * N := by nlinarith
    have hdiv : A₃ * (n : ℝ) ^ (1 / 32 : ℝ) / (Q : ℝ) ≤
        8 * A₃ * N ^ (1 / 32 : ℝ) / N ^ (1 / 2 : ℝ) := by
      calc A₃ * (n : ℝ) ^ (1 / 32 : ℝ) / (Q : ℝ)
          ≤ A₃ * (2 * N ^ (1 / 32 : ℝ)) / ((1 / 4 : ℝ) * N ^ (1 / 2 : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn32 hA₃.le) (by positivity) hQ_ge_c
        _ = 8 * A₃ * N ^ (1 / 32 : ℝ) / N ^ (1 / 2 : ℝ) := by ring
    have hpow2 : N ^ (17 / 32 : ℝ) ≤ N ^ (11 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    calc |(∏ p ∈ primesThrough Q, (1 + localTerm n p)) - singularSeriesS n| * ((n : ℝ) * E)
        ≤ (8 * A₃ * N ^ (1 / 32 : ℝ) / N ^ (1 / 2 : ℝ)) * (2 * N) :=
          mul_le_mul (h.trans hdiv) hne (by positivity) (by positivity)
      _ = 16 * A₃ * (N ^ (1 / 32 : ℝ) * N ^ (1 : ℝ) / N ^ (1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 16 * A₃ * N ^ (17 / 32 : ℝ) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_sub hN0]; norm_num
      _ ≤ 16 * A₃ * N ^ (11 / 16 : ℝ) := mul_le_mul_of_nonneg_left hpow2 (by positivity)
  have hP1_bd : ‖P1‖ ≤ 400000 * N ^ (11 / 16 : ℝ) := by
    dsimp only [P1]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hE_pos.le]
    have hconv := prime_power_conv_error n hn2
    have hsqrt_le : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * N ^ (1 / 2 : ℝ) := by
      have h1 : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hnr.le]
        rw [sq]; exact_mod_cast Nat.sqrt_le n
      have h2 : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hnle
      have h3 : Real.sqrt (2 * N) = Real.sqrt 2 * Real.sqrt N := Real.sqrt_mul (by norm_num) N
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsqN : 2 ≤ Real.sqrt N := by rw [Real.le_sqrt (by norm_num) hN0.le]; linarith
      push_cast
      rw [← Real.sqrt_eq_rpow]
      nlinarith
    have hlogn_le : Real.log (n : ℝ) ≤ 32 * N ^ (1 / 16 : ℝ) := by
      have h1 : Real.log (n : ℝ) = 16 * Real.log ((n : ℝ) ^ (1 / 16 : ℝ)) := by
        rw [Real.log_rpow hnr]; ring
      have h2 : Real.log ((n : ℝ) ^ (1 / 16 : ℝ)) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnr _)).trans (by linarith)
      have h3 : (n : ℝ) ^ (1 / 16 : ℝ) ≤ 2 * N ^ (1 / 16 : ℝ) := by
        calc (n : ℝ) ^ (1 / 16 : ℝ)
            ≤ (2 * N) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow hnr.le hnle (by norm_num)
          _ = (2 : ℝ) ^ (1 / 16 : ℝ) * N ^ (1 / 16 : ℝ) := Real.mul_rpow (by norm_num) hN0.le
          _ ≤ 2 * N ^ (1 / 16 : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
              calc (2 : ℝ) ^ (1 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
      linarith
    have hlog2_le : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne'
      have hlog : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogn_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) this
      push_cast
      nlinarith
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ 32768 * N ^ (3 / 16 : ℝ) := by
      calc (Real.log (n : ℝ)) ^ 3
          ≤ (32 * N ^ (1 / 16 : ℝ)) ^ 3 := pow_le_pow_left₀ hlogn_nonneg hlogn_le 3
        _ = 32768 * (N ^ (1 / 16 : ℝ)) ^ 3 := by ring
        _ = 32768 * N ^ (3 / 16 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    have hcomb : 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        400000 * N ^ (11 / 16 : ℝ) := by
      have hstep1 : 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
          2 * (2 * N ^ (1 / 2 : ℝ)) * (3 * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
        have ha : 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (2 * N ^ (1 / 2 : ℝ)) := by linarith
        have hb := mul_le_mul ha hlog2_le (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      have hstep2 : 2 * (2 * N ^ (1 / 2 : ℝ)) * (3 * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 =
          12 * N ^ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 3 := by ring
      -- 12 * 32768 = 393216; wait let's bump 400000 -> 400000 and 500000 -> 500000!
      have hstep3 : 12 * N ^ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤
          12 * N ^ (1 / 2 : ℝ) * (32768 * N ^ (3 / 16 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog3 (by positivity)
      have hstep4 : 12 * N ^ (1 / 2 : ℝ) * (32768 * N ^ (3 / 16 : ℝ)) = 393216 * N ^ (11 / 16 : ℝ) := by
        have : N ^ (1 / 2 : ℝ) * N ^ (3 / 16 : ℝ) = N ^ (11 / 16 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
        linarith
      linarith [Real.rpow_nonneg hN0.le (11 / 16 : ℝ)]
    calc |mangoldtConvolution n - goldbachR n| * E
        ≤ |mangoldtConvolution n - goldbachR n| * 1 := mul_le_mul_of_nonneg_left hE_le1 (abs_nonneg _)
      _ = |mangoldtConvolution n - goldbachR n| := mul_one _
      _ ≤ 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := hconv
      _ ≤ 400000 * N ^ (11 / 16 : ℝ) := hcomb
  calc ‖P1 + P2 + P3 + P4‖
      ≤ ‖P1‖ + ‖P2‖ + ‖P3‖ + ‖P4‖ := by
        have h1 := norm_add_le (P1 + P2 + P3) P4
        have h2 := norm_add_le (P1 + P2) P3
        have h3 := norm_add_le P1 P2
        linarith
    _ ≤ (400000 + 8 * A₁ + 16 * A₂ + 16 * A₃) * N ^ (11 / 16 : ℝ) := by linarith
    _ ≤ 500000 * (A₁ + A₂ + A₃ + 1) * N ^ (11 / 16 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
        linarith


/-- Public consumer of the original same-file finite twin-product estimate. -/
lemma footprint_finite_prod_sub_tprod_twin (P : ℕ) (hP : 2 ≤ P) :
    0 ≤ (∏ p ∈ Finset.range (P + 1), twinFactor p) - twinConst ∧
    (∏ p ∈ Finset.range (P + 1), twinFactor p) - twinConst ≤ 2 / (P : ℝ) :=
  finite_prod_sub_tprod_twin P hP

/-- Public consumer of the original same-file prime-factor estimate. -/
lemma footprint_odd_prime_factor_prod_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ C * (n : ℝ) ^ ε :=
  odd_prime_factor_prod_le hε

end EulerAndDiscrepancy

end

end KcDeviation
