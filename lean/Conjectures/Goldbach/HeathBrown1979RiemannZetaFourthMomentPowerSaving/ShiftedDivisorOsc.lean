import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorCore
import Mathlib.MeasureTheory.Integral.Prod

namespace HeathBrown1979

open Complex Real MeasureTheory Finset Set Filter
open scoped BigOperators Topology

noncomputable section

private lemma norm_add3_le (a b c : ℂ) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (add_le_add_left (norm_add_le a b) ‖c‖)

private lemma norm_add4_le (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le (a + b + c) d).trans (add_le_add_left (norm_add3_le a b c) ‖d‖)

/-! ### Section 1: Weighted 1D Van der Corput and 1D IBP bounds -/

/-- Weighted 1D first-derivative Van der Corput bound via integration by parts. -/
theorem weighted_vanDerCorput_first_deriv {F F' F'' : ℝ → ℝ} {g g' : ℝ → ℂ} {a b μ : ℝ}
    (hab : a ≤ b) (hμ : 0 < μ)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hF''_cont : ContinuousOn F'' (Set.Icc a b))
    (hmono : (∀ t ∈ Set.Icc a b, 0 ≤ F'' t) ∨ (∀ t ∈ Set.Icc a b, F'' t ≤ 0))
    (hbd : ∀ t ∈ Set.Icc a b, μ ≤ |F' t|)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc a b)) :
    ‖∫ t in a..b, g t * Complex.exp ((F t : ℂ) * Complex.I)‖ ≤
      (4 / μ) * (‖g b‖ + ∫ t in a..b, ‖g' t‖) := by
  let clamp : ℝ → ℝ := fun t => max a (min b t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc a b := fun t =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc a b, clamp t = t := fun t ht => by
    dsimp only [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let e : ℝ → ℂ := fun t => Complex.exp ((F (clamp t) : ℂ) * Complex.I)
  let E : ℝ → ℂ := fun t => ∫ s in a..t, e s
  have hFc : ContinuousOn F (Set.Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (hFc.comp_continuous hclamp_cont hclamp_mem)).mul continuous_const)
  have hE_bd : ∀ t ∈ Set.Icc a b, ‖E t‖ ≤ 4 / μ := by
    intro t ht
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    have hcongr : E t = ∫ s in a..t, Complex.exp ((F s : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      simp only [e, hclamp_eq s (hsub hs)]
    rw [hcongr]
    exact AnalyticNumberTheory.ExponentialSums.vanDerCorput_integral_first_deriv ht.1 hμ
      (fun s hs => hF s (hsub hs)) (fun s hs => hF' s (hsub hs)) (hF''_cont.mono hsub)
      (hmono.imp (fun h s hs => h s (hsub hs)) (fun h s hs => h s (hsub hs)))
      (fun s hs => hbd s (hsub hs))
  have hE_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt E (e t) t := fun t _ =>
    intervalIntegral.integral_hasDerivAt_right (he_cont.intervalIntegrable a t)
      (he_cont.stronglyMeasurableAtFilter _ _) he_cont.continuousAt
  have hg_uIcc : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t := by
    rw [Set.uIcc_of_le hab]; exact hg
  have hg'_int : IntervalIntegrable g' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg'_cont.integrableOn_Icc
  have he_int : IntervalIntegrable e volume a b := he_cont.intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_uIcc hE_deriv hg'_int he_int
  have hEa : E a = 0 := intervalIntegral.integral_same
  have hcongr_lhs : ∫ t in a..b, g t * Complex.exp ((F t : ℂ) * Complex.I) =
      ∫ t in a..b, g t * e t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    simp only [e, hclamp_eq t ht]
  rw [hcongr_lhs, hibp, hEa, mul_zero, sub_zero]
  have hterm1 : ‖g b * E b‖ ≤ (4 / μ) * ‖g b‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hE_bd b (Set.right_mem_Icc.mpr hab)) (norm_nonneg _)
  have hterm2 : ‖∫ t in a..b, g' t * E t‖ ≤ (4 / μ) * ∫ t in a..b, ‖g' t‖ := by
    have hE_cont : Continuous E :=
      intervalIntegral.continuous_primitive (fun x y => he_cont.intervalIntegrable x y) a
    have hprod_int : IntervalIntegrable (fun t => ‖g' t * E t‖) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hg'_cont.mul hE_cont.continuousOn).norm).integrableOn_Icc
    have hrhs_int : IntervalIntegrable (fun t => (4 / μ) * ‖g' t‖) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hg'_cont.norm.const_mul (4 / μ)).integrableOn_Icc
    calc ‖∫ t in a..b, g' t * E t‖
        ≤ ∫ t in a..b, ‖g' t * E t‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, (4 / μ) * ‖g' t‖ := by
          refine intervalIntegral.integral_mono_on hab hprod_int hrhs_int fun t ht => ?_
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hE_bd t ht) (norm_nonneg _)
      _ = (4 / μ) * ∫ t in a..b, ‖g' t‖ := intervalIntegral.integral_const_mul _ _
  calc ‖g b * E b - ∫ t in a..b, g' t * E t‖
      ≤ ‖g b * E b‖ + ‖∫ t in a..b, g' t * E t‖ := norm_sub_le _ _
    _ ≤ (4 / μ) * ‖g b‖ + (4 / μ) * ∫ t in a..b, ‖g' t‖ := add_le_add hterm1 hterm2
    _ = (4 / μ) * (‖g b‖ + ∫ t in a..b, ‖g' t‖) := by ring

/-- One-step IBP for ∫_a^b u(t) * exp(i F(t)) dt with u(a) = u(b) = 0 and F' * q = 1. -/
lemma ibp_osc_step {a b : ℝ} (hab : a ≤ b) {F F' q q' : ℝ → ℝ} {u u' : ℝ → ℂ}
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hFq : ∀ t ∈ Set.Icc a b, F' t * q t = 1)
    (hq : ∀ t ∈ Set.Icc a b, HasDerivAt q (q' t) t)
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t)
    (hq'_cont : ContinuousOn q' (Set.Icc a b))
    (hu'_cont : ContinuousOn u' (Set.Icc a b))
    (hua : u a = 0) (hub : u b = 0) :
    ∫ t in a..b, u t * Complex.exp ((F t : ℂ) * Complex.I) =
      Complex.I * ∫ t in a..b,
        (u' t * (q t : ℂ) + u t * (q' t : ℂ)) * Complex.exp ((F t : ℂ) * Complex.I) := by
  let w : ℝ → ℂ := fun t => u t * (q t : ℂ)
  let w' : ℝ → ℂ := fun t => u' t * (q t : ℂ) + u t * (q' t : ℂ)
  let v : ℝ → ℂ := fun t => Complex.exp ((F t : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun t => (F' t : ℂ) * Complex.I * Complex.exp ((F t : ℂ) * Complex.I)
  have hw : ∀ t ∈ Set.uIcc a b, HasDerivAt w (w' t) t := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    exact (hu t ht).mul (hq t ht).ofReal_comp
  have hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    have h1 : HasDerivAt (fun s => (F s : ℂ) * Complex.I) ((F' t : ℂ) * Complex.I) t :=
      (hF t ht).ofReal_comp.mul_const Complex.I
    convert h1.cexp using 1
    dsimp only [v']; ring
  have hq_cont : ContinuousOn q (Set.Icc a b) := fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u (Set.Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn F (Set.Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hF'_cont : ContinuousOn F' (Set.Icc a b) := by
    have hq_ne : ∀ t ∈ Set.Icc a b, q t ≠ 0 := fun t ht hz => by
      have := hFq t ht; rw [hz, mul_zero] at this; norm_num at this
    exact (hq_cont.inv₀ hq_ne).congr fun t ht => eq_inv_of_mul_eq_one_left (hFq t ht)
  have hw' : IntervalIntegrable w' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hu'_cont.mul (Complex.continuous_ofReal.comp_continuousOn hq_cont)).add
        (hu_cont.mul (Complex.continuous_ofReal.comp_continuousOn hq'_cont))).integrableOn_Icc
  have hv' : IntervalIntegrable v' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((Complex.continuous_ofReal.comp_continuousOn hF'_cont).mul continuousOn_const).mul
        (Complex.continuous_exp.comp_continuousOn
          ((Complex.continuous_ofReal.comp_continuousOn hF_cont).mul continuousOn_const))).integrableOn_Icc
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw hv hw' hv'
  have hwa : w a = 0 := by simp [w, hua]
  have hwb : w b = 0 := by simp [w, hub]
  rw [hwa, hwb, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hlhs : ∫ t in a..b, w t * v' t =
      Complex.I * ∫ t in a..b, u t * Complex.exp ((F t : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    have hFqC : (F' t : ℂ) * (q t : ℂ) = 1 := by exact_mod_cast hFq t ht
    dsimp only [w, v']
    calc u t * (q t : ℂ) * ((F' t : ℂ) * Complex.I * Complex.exp ((F t : ℂ) * Complex.I))
        = Complex.I * (u t * (((F' t : ℂ) * (q t : ℂ)) * Complex.exp ((F t : ℂ) * Complex.I))) := by ring
      _ = Complex.I * (u t * Complex.exp ((F t : ℂ) * Complex.I)) := by rw [hFqC, one_mul]
  rw [hlhs] at hibp
  have hmul := congrArg (fun z : ℂ => -Complex.I * z) hibp
  have hI : -Complex.I * (Complex.I * ∫ t in a..b, u t * Complex.exp ((F t : ℂ) * Complex.I)) =
      ∫ t in a..b, u t * Complex.exp ((F t : ℂ) * Complex.I) := by
    rw [← mul_assoc]
    have : -Complex.I * Complex.I = 1 := by simp
    rw [this, one_mul]
  rw [hI] at hmul
  rw [hmul]
  ring

/-- Two-fold IBP bound for oscillatory integrals with vanishing u, u' at endpoints. -/
theorem ibp_osc_two_bound {a b L Au Bq : ℝ} (hab : a ≤ b) (hL : 0 < L) (hAu : 0 ≤ Au) (hBq : 0 ≤ Bq)
    {F F' q q1 q2 : ℝ → ℝ} {u u1 u2 : ℝ → ℂ}
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hFq : ∀ t ∈ Set.Icc a b, F' t * q t = 1)
    (hq1 : ∀ t ∈ Set.Icc a b, HasDerivAt q (q1 t) t)
    (hq2 : ∀ t ∈ Set.Icc a b, HasDerivAt q1 (q2 t) t)
    (hq2c : ContinuousOn q2 (Set.Icc a b))
    (hu1 : ∀ t ∈ Set.Icc a b, HasDerivAt u (u1 t) t)
    (hu2 : ∀ t ∈ Set.Icc a b, HasDerivAt u1 (u2 t) t)
    (hu2c : ContinuousOn u2 (Set.Icc a b))
    (hvan0 : u a = 0 ∧ u b = 0) (hvan1 : u1 a = 0 ∧ u1 b = 0)
    (hbq0 : ∀ t ∈ Set.Icc a b, |q t| ≤ Bq)
    (hbq1 : ∀ t ∈ Set.Icc a b, |q1 t| ≤ Bq / L)
    (hbq2 : ∀ t ∈ Set.Icc a b, |q2 t| ≤ Bq / L ^ 2)
    (hbu0 : ∀ t ∈ Set.Icc a b, ‖u t‖ ≤ Au)
    (hbu1 : ∀ t ∈ Set.Icc a b, ‖u1 t‖ ≤ Au / L)
    (hbu2 : ∀ t ∈ Set.Icc a b, ‖u2 t‖ ≤ Au / L ^ 2) :
    ‖∫ t in a..b, u t * Complex.exp ((F t : ℂ) * Complex.I)‖ ≤
      6 * (b - a) * Au * (Bq / L) ^ 2 := by
  let v1 : ℝ → ℂ := fun t => u1 t * (q t : ℂ) + u t * (q1 t : ℂ)
  let v1' : ℝ → ℂ := fun t => u2 t * (q t : ℂ) + 2 * u1 t * (q1 t : ℂ) + u t * (q2 t : ℂ)
  have hq1c : ContinuousOn q1 (Set.Icc a b) := fun t ht => (hq2 t ht).continuousAt.continuousWithinAt
  have hqc : ContinuousOn q (Set.Icc a b) := fun t ht => (hq1 t ht).continuousAt.continuousWithinAt
  have hu1c : ContinuousOn u1 (Set.Icc a b) := fun t ht => (hu2 t ht).continuousAt.continuousWithinAt
  have huc : ContinuousOn u (Set.Icc a b) := fun t ht => (hu1 t ht).continuousAt.continuousWithinAt
  have hv1d : ∀ t ∈ Set.Icc a b, HasDerivAt v1 (v1' t) t := fun t ht => by
    have hd := ((hu2 t ht).mul (hq1 t ht).ofReal_comp).add ((hu1 t ht).mul (hq2 t ht).ofReal_comp)
    refine hd.congr_deriv ?_; dsimp only [v1']; ring
  have hv1'c : ContinuousOn v1' (Set.Icc a b) :=
    ((hu2c.mul (Complex.continuous_ofReal.comp_continuousOn hqc)).add
      ((continuousOn_const.mul hu1c).mul (Complex.continuous_ofReal.comp_continuousOn hq1c))).add
      (huc.mul (Complex.continuous_ofReal.comp_continuousOn hq2c))
  have hv1_van : v1 a = 0 ∧ v1 b = 0 := by
    simp [v1, hvan0.1, hvan0.2, hvan1.1, hvan1.2]
  have hs1 := ibp_osc_step hab hF hFq hq1 hu1 hq1c hu1c hvan0.1 hvan0.2
  have hs2 := ibp_osc_step hab hF hFq hq1 hv1d hq1c hv1'c hv1_van.1 hv1_van.2
  rw [hs1, hs2, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
  let v2 : ℝ → ℂ := fun t => v1' t * (q t : ℂ) + v1 t * (q1 t : ℂ)
  have hFc : ContinuousOn F (Set.Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hv2_cont : ContinuousOn (fun t => v2 t * Complex.exp ((F t : ℂ) * Complex.I)) (Set.Icc a b) :=
    ((hv1'c.mul (Complex.continuous_ofReal.comp_continuousOn hqc)).add
      (((hu1c.mul (Complex.continuous_ofReal.comp_continuousOn hqc)).add
        (huc.mul (Complex.continuous_ofReal.comp_continuousOn hq1c))).mul
        (Complex.continuous_ofReal.comp_continuousOn hq1c))).mul
      (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hFc).mul continuousOn_const))
  have hv2_bd : ∀ t ∈ Set.Icc a b, ‖v2 t‖ ≤ 6 * Au * (Bq / L) ^ 2 := by
    intro t ht
    have h1 : ‖v1 t‖ ≤ 2 * Au * Bq / L := by
      calc ‖v1 t‖ ≤ ‖u1 t * (q t : ℂ)‖ + ‖u t * (q1 t : ℂ)‖ := norm_add_le _ _
        _ = ‖u1 t‖ * |q t| + ‖u t‖ * |q1 t| := by simp [Complex.norm_real]
        _ ≤ (Au / L) * Bq + Au * (Bq / L) := add_le_add
            (mul_le_mul (hbu1 t ht) (hbq0 t ht) (abs_nonneg _) (by positivity))
            (mul_le_mul (hbu0 t ht) (hbq1 t ht) (abs_nonneg _) hAu)
        _ = 2 * Au * Bq / L := by ring
    have h1' : ‖v1' t‖ ≤ 4 * Au * Bq / L ^ 2 := by
      have ha : ‖u2 t * (q t : ℂ)‖ ≤ Au * Bq / L ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hbu2 t ht) (hbq0 t ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hb : ‖2 * u1 t * (q1 t : ℂ)‖ ≤ 2 * (Au * Bq / L ^ 2) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hbu1 t ht) (by norm_num))
          (hbq1 t ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hc : ‖u t * (q2 t : ℂ)‖ ≤ Au * Bq / L ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hbu0 t ht) (hbq2 t ht) (abs_nonneg _) hAu).trans_eq (by ring)
      have htri := norm_add3_le (u2 t * (q t : ℂ)) (2 * u1 t * (q1 t : ℂ)) (u t * (q2 t : ℂ))
      have heq : 4 * Au * Bq / L ^ 2 = Au * Bq / L ^ 2 + 2 * (Au * Bq / L ^ 2) + Au * Bq / L ^ 2 := by ring
      rw [heq]; linarith only [htri, ha, hb, hc]
    calc ‖v2 t‖ ≤ ‖v1' t * (q t : ℂ)‖ + ‖v1 t * (q1 t : ℂ)‖ := norm_add_le _ _
      _ = ‖v1' t‖ * |q t| + ‖v1 t‖ * |q1 t| := by simp [Complex.norm_real]
      _ ≤ (4 * Au * Bq / L ^ 2) * Bq + (2 * Au * Bq / L) * (Bq / L) := add_le_add
          (mul_le_mul h1' (hbq0 t ht) (abs_nonneg _) (by positivity))
          (mul_le_mul h1 (hbq1 t ht) (abs_nonneg _) (by positivity))
      _ = 6 * Au * (Bq / L) ^ 2 := by ring
  calc ‖∫ t in a..b, v2 t * Complex.exp ((F t : ℂ) * Complex.I)‖
      ≤ ∫ t in a..b, ‖v2 t * Complex.exp ((F t : ℂ) * Complex.I)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _t in a..b, 6 * Au * (Bq / L) ^ 2 := by
        refine intervalIntegral.integral_mono_on hab
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hv2_cont.norm.integrableOn_Icc)
          intervalIntegrable_const fun t ht => ?_
        rw [norm_mul, show (F t : ℂ) * Complex.I = ((F t : ℝ) : ℂ) * Complex.I from rfl,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hv2_bd t ht
    _ = 6 * (b - a) * Au * (Bq / L) ^ 2 := by simp; ring

/-- Three-fold IBP bound for oscillatory integrals with vanishing u, u', u'' at endpoints. -/
theorem ibp_osc_three_bound {a b L Au Bq : ℝ} (hab : a ≤ b) (hL : 0 < L) (hAu : 0 ≤ Au) (hBq : 0 ≤ Bq)
    {F F' q q1 q2 q3 : ℝ → ℝ} {u u1 u2 u3 : ℝ → ℂ}
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hFq : ∀ t ∈ Set.Icc a b, F' t * q t = 1)
    (hq1 : ∀ t ∈ Set.Icc a b, HasDerivAt q (q1 t) t)
    (hq2 : ∀ t ∈ Set.Icc a b, HasDerivAt q1 (q2 t) t)
    (hq3 : ∀ t ∈ Set.Icc a b, HasDerivAt q2 (q3 t) t)
    (hq3c : ContinuousOn q3 (Set.Icc a b))
    (hu1 : ∀ t ∈ Set.Icc a b, HasDerivAt u (u1 t) t)
    (hu2 : ∀ t ∈ Set.Icc a b, HasDerivAt u1 (u2 t) t)
    (hu3 : ∀ t ∈ Set.Icc a b, HasDerivAt u2 (u3 t) t)
    (hu3c : ContinuousOn u3 (Set.Icc a b))
    (hvan0 : u a = 0 ∧ u b = 0) (hvan1 : u1 a = 0 ∧ u1 b = 0) (hvan2 : u2 a = 0 ∧ u2 b = 0)
    (hbq0 : ∀ t ∈ Set.Icc a b, |q t| ≤ Bq)
    (hbq1 : ∀ t ∈ Set.Icc a b, |q1 t| ≤ Bq / L)
    (hbq2 : ∀ t ∈ Set.Icc a b, |q2 t| ≤ Bq / L ^ 2)
    (hbq3 : ∀ t ∈ Set.Icc a b, |q3 t| ≤ Bq / L ^ 3)
    (hbu0 : ∀ t ∈ Set.Icc a b, ‖u t‖ ≤ Au)
    (hbu1 : ∀ t ∈ Set.Icc a b, ‖u1 t‖ ≤ Au / L)
    (hbu2 : ∀ t ∈ Set.Icc a b, ‖u2 t‖ ≤ Au / L ^ 2)
    (hbu3 : ∀ t ∈ Set.Icc a b, ‖u3 t‖ ≤ Au / L ^ 3) :
    ‖∫ t in a..b, u t * Complex.exp ((F t : ℂ) * Complex.I)‖ ≤
      48 * (b - a) * Au * (Bq / L) ^ 3 := by
  let v1 : ℝ → ℂ := fun t => u1 t * (q t : ℂ) + u t * (q1 t : ℂ)
  let v1' : ℝ → ℂ := fun t => u2 t * (q t : ℂ) + 2 * u1 t * (q1 t : ℂ) + u t * (q2 t : ℂ)
  let v1'' : ℝ → ℂ := fun t =>
    u3 t * (q t : ℂ) + 3 * u2 t * (q1 t : ℂ) + 3 * u1 t * (q2 t : ℂ) + u t * (q3 t : ℂ)
  have hq2c : ContinuousOn q2 (Set.Icc a b) := fun t ht => (hq3 t ht).continuousAt.continuousWithinAt
  have hq1c : ContinuousOn q1 (Set.Icc a b) := fun t ht => (hq2 t ht).continuousAt.continuousWithinAt
  have hqc : ContinuousOn q (Set.Icc a b) := fun t ht => (hq1 t ht).continuousAt.continuousWithinAt
  have hu2c : ContinuousOn u2 (Set.Icc a b) := fun t ht => (hu3 t ht).continuousAt.continuousWithinAt
  have hu1c : ContinuousOn u1 (Set.Icc a b) := fun t ht => (hu2 t ht).continuousAt.continuousWithinAt
  have huc : ContinuousOn u (Set.Icc a b) := fun t ht => (hu1 t ht).continuousAt.continuousWithinAt
  have hv1d : ∀ t ∈ Set.Icc a b, HasDerivAt v1 (v1' t) t := fun t ht => by
    have hd := ((hu2 t ht).mul (hq1 t ht).ofReal_comp).add ((hu1 t ht).mul (hq2 t ht).ofReal_comp)
    refine hd.congr_deriv ?_; dsimp only [v1']; ring
  have hv1'd : ∀ t ∈ Set.Icc a b, HasDerivAt v1' (v1'' t) t := fun t ht => by
    have h1 := (hu3 t ht).mul (hq1 t ht).ofReal_comp
    have h2 := ((hu2 t ht).const_mul (2 : ℂ)).mul (hq2 t ht).ofReal_comp
    have h3 := (hu1 t ht).mul (hq3 t ht).ofReal_comp
    refine ((h1.add h2).add h3).congr_deriv ?_; dsimp only [v1'']; ring
  have hv1''c : ContinuousOn v1'' (Set.Icc a b) :=
    (((hu3c.mul (Complex.continuous_ofReal.comp_continuousOn hqc)).add
      ((continuousOn_const.mul hu2c).mul (Complex.continuous_ofReal.comp_continuousOn hq1c))).add
      ((continuousOn_const.mul hu1c).mul (Complex.continuous_ofReal.comp_continuousOn hq2c))).add
      (huc.mul (Complex.continuous_ofReal.comp_continuousOn hq3c))
  have hv1_van : v1 a = 0 ∧ v1 b = 0 := by simp [v1, hvan0.1, hvan0.2, hvan1.1, hvan1.2]
  have hv1'_van : v1' a = 0 ∧ v1' b = 0 := by
    simp [v1', hvan0.1, hvan0.2, hvan1.1, hvan1.2, hvan2.1, hvan2.2]
  have hs1 := ibp_osc_step hab hF hFq hq1 hu1 hq1c hu1c hvan0.1 hvan0.2
  rw [hs1, norm_mul, Complex.norm_I, one_mul]
  have hv1_b0 : ∀ t ∈ Set.Icc a b, ‖v1 t‖ ≤ 8 * Au * Bq / L := by
    intro t ht
    have h1 : ‖v1 t‖ ≤ 2 * (Au * Bq / L) := by
      calc ‖v1 t‖ ≤ ‖u1 t * (q t : ℂ)‖ + ‖u t * (q1 t : ℂ)‖ := norm_add_le _ _
        _ = ‖u1 t‖ * |q t| + ‖u t‖ * |q1 t| := by simp [Complex.norm_real]
        _ ≤ (Au / L) * Bq + Au * (Bq / L) := add_le_add
            (mul_le_mul (hbu1 t ht) (hbq0 t ht) (abs_nonneg _) (by positivity))
            (mul_le_mul (hbu0 t ht) (hbq1 t ht) (abs_nonneg _) hAu)
        _ = 2 * (Au * Bq / L) := by ring
    have hnn : 0 ≤ Au * Bq / L := by positivity
    have heq : 8 * Au * Bq / L = 8 * (Au * Bq / L) := by ring
    rw [heq]; linarith only [h1, hnn]
  have hv1_b1 : ∀ t ∈ Set.Icc a b, ‖v1' t‖ ≤ (8 * Au * Bq / L) / L := by
    intro t ht
    have ha : ‖u2 t * (q t : ℂ)‖ ≤ Au * Bq / L ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hbu2 t ht) (hbq0 t ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hb : ‖2 * u1 t * (q1 t : ℂ)‖ ≤ 2 * (Au * Bq / L ^ 2) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hbu1 t ht) (by norm_num))
        (hbq1 t ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hc : ‖u t * (q2 t : ℂ)‖ ≤ Au * Bq / L ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hbu0 t ht) (hbq2 t ht) (abs_nonneg _) hAu).trans_eq (by ring)
    have htri := norm_add3_le (u2 t * (q t : ℂ)) (2 * u1 t * (q1 t : ℂ)) (u t * (q2 t : ℂ))
    have hnn : 0 ≤ Au * Bq / L ^ 2 := by positivity
    have heq : (8 * Au * Bq / L) / L = 8 * (Au * Bq / L ^ 2) := by ring
    rw [heq]; linarith only [htri, ha, hb, hc, hnn]
  have hv1_b2 : ∀ t ∈ Set.Icc a b, ‖v1'' t‖ ≤ (8 * Au * Bq / L) / L ^ 2 := by
    intro t ht
    have ha : ‖u3 t * (q t : ℂ)‖ ≤ Au * Bq / L ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hbu3 t ht) (hbq0 t ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hb : ‖3 * u2 t * (q1 t : ℂ)‖ ≤ 3 * (Au * Bq / L ^ 3) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hbu2 t ht) (by norm_num))
        (hbq1 t ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hc : ‖3 * u1 t * (q2 t : ℂ)‖ ≤ 3 * (Au * Bq / L ^ 3) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hbu1 t ht) (by norm_num))
        (hbq2 t ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hd : ‖u t * (q3 t : ℂ)‖ ≤ Au * Bq / L ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hbu0 t ht) (hbq3 t ht) (abs_nonneg _) hAu).trans_eq (by ring)
    have htri := norm_add4_le (u3 t * (q t : ℂ)) (3 * u2 t * (q1 t : ℂ))
      (3 * u1 t * (q2 t : ℂ)) (u t * (q3 t : ℂ))
    have heq : (8 * Au * Bq / L) / L ^ 2 = 8 * (Au * Bq / L ^ 3) := by ring
    rw [heq]; linarith only [htri, ha, hb, hc, hd]
  have htwo := ibp_osc_two_bound hab hL (by positivity : 0 ≤ 8 * Au * Bq / L) hBq
    hF hFq hq1 hq2 hq2c hv1d hv1'd hv1''c hv1_van hv1'_van hbq0 hbq1 hbq2 hv1_b0 hv1_b1 hv1_b2
  calc ‖∫ t in a..b, v1 t * Complex.exp ((F t : ℂ) * Complex.I)‖
      ≤ 6 * (b - a) * (8 * Au * Bq / L) * (Bq / L) ^ 2 := htwo
    _ = 48 * (b - a) * Au * (Bq / L) ^ 3 := by ring

/-! ### Section 2: Compact rectangle Fubini & continuity helpers -/

lemma continuousOn_intervalIntegral_right {w1 w2 z1 z2 : ℝ} (hw12 : w1 ≤ w2)
    {K : ℝ → ℝ → ℂ} (hK : ContinuousOn (Function.uncurry K) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2)) :
    ContinuousOn (fun z => ∫ w in w1..w2, K w z) (Set.Icc z1 z2) := by
  obtain ⟨CK, hCK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  intro z₀ hz₀
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => max CK 0)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hsub : Set.uIoc w1 w2 ⊆ Set.Icc w1 w2 := by
      rw [Set.uIoc_of_le hw12]; exact Set.Ioc_subset_Icc_self
    exact ((hK.comp (continuousOn_id.prodMk continuousOn_const) fun w hw => ⟨hw, hz⟩).aestronglyMeasurable
      measurableSet_Icc).mono_measure (Measure.restrict_mono hsub le_rfl)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards with w hw
    rw [Set.uIoc_of_le hw12] at hw
    exact (hCK (w, z) ⟨⟨hw.1.le, hw.2⟩, hz⟩).trans (le_max_left _ _)
  · filter_upwards with w hw
    rw [Set.uIoc_of_le hw12] at hw
    have hmem : (w, z₀) ∈ Set.Icc w1 w2 ×ˢ Set.Icc z1 z2 := ⟨⟨hw.1.le, hw.2⟩, hz₀⟩
    exact (hK (w, z₀) hmem).comp (continuousWithinAt_const.prodMk continuousWithinAt_id)
      (fun z hz => ⟨⟨hw.1.le, hw.2⟩, hz⟩)

lemma continuousOn_intervalIntegral_left {w1 w2 z1 z2 : ℝ} (hz12 : z1 ≤ z2)
    {K : ℝ → ℝ → ℂ} (hK : ContinuousOn (Function.uncurry K) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2)) :
    ContinuousOn (fun w => ∫ z in z1..z2, K w z) (Set.Icc w1 w2) := by
  have hK' : ContinuousOn (Function.uncurry (fun z w => K w z)) (Set.Icc z1 z2 ×ˢ Set.Icc w1 w2) :=
    hK.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  exact continuousOn_intervalIntegral_right hz12 hK'

lemma intervalIntegral_swap_of_continuousOn {w1 w2 z1 z2 : ℝ} (hw12 : w1 ≤ w2) (hz12 : z1 ≤ z2)
    {G : ℝ → ℝ → ℂ} (hGc : ContinuousOn (Function.uncurry G) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2)) :
    ∫ z in z1..z2, ∫ w in w1..w2, G w z = ∫ w in w1..w2, ∫ z in z1..z2, G w z := by
  simp_rw [intervalIntegral.integral_of_le hz12, intervalIntegral.integral_of_le hw12]
  have hint : Integrable (Function.uncurry (fun z w => G w z))
      ((volume.restrict (Set.Ioc z1 z2)).prod (volume.restrict (Set.Ioc w1 w2))) := by
    rw [Measure.prod_restrict]
    have hsub : Set.Ioc z1 z2 ×ˢ Set.Ioc w1 w2 ⊆ Set.Icc z1 z2 ×ˢ Set.Icc w1 w2 :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    have hcomp : ContinuousOn (Function.uncurry (fun z w => G w z)) (Set.Icc z1 z2 ×ˢ Set.Icc w1 w2) :=
      hGc.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
    exact (hcomp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  exact MeasureTheory.integral_integral_swap hint

/-! ### Section 3: 2D product-phase oscillatory integral theorem (zero 2D stationary phase) -/

private lemma osc_2d_quadrant_pos_pos
    {w1 w2 z1 z2 w0 cP lam mP mL dw dz M0 Mw Mz Mwz Lw Lz : ℝ}
    (hw12 : w1 ≤ w2) (hz12 : z1 ≤ z2) (hcP : 0 < cP) (hlam : 0 < lam)
    (hmP : 0 < mP) (hmL : 0 < mL) (hdw : dw = (lam * mP) ^ (-(1 / 2 : ℝ)))
    (hdz : dz = (cP * mL) ^ (-(1 / 2 : ℝ)))
    (hM0 : 0 ≤ M0) (hMw : 0 ≤ Mw) (hMz : 0 ≤ Mz) (hMwz : 0 ≤ Mwz)
    (hLz : z2 - z1 ≤ Lz) (hLw_pos : 0 < Lw) (hLz_nn : 0 ≤ Lz)
    (hw0_lo : w0 + dw ≤ w1) (hw2_hi : w2 - w0 ≤ Lw)
    {Psi Psi' Psi'' Lam Lam' Lam'' : ℝ → ℝ}
    (hP : ∀ w ∈ Set.Icc w1 w2, HasDerivAt Psi (Psi' w) w)
    (hP' : ∀ w ∈ Set.Icc w1 w2, HasDerivAt Psi' (Psi'' w) w)
    (hP''c : ContinuousOn Psi'' (Set.Icc w1 w2))
    (hP_lo : ∀ w ∈ Set.Icc w1 w2, cP ≤ Psi w)
    (hP'_lo : ∀ w ∈ Set.Icc w1 w2, mP * (w - w0) ≤ Psi' w)
    (hP''_nn : ∀ w ∈ Set.Icc w1 w2, 0 ≤ Psi'' w)
    (hL : ∀ z ∈ Set.Icc z1 z2, HasDerivAt Lam (Lam' z) z)
    (hL' : ∀ z ∈ Set.Icc z1 z2, HasDerivAt Lam' (Lam'' z) z)
    (hL''c : ContinuousOn Lam'' (Set.Icc z1 z2))
    (hL_lo : ∀ z ∈ Set.Icc z1 z2, lam ≤ Lam z)
    (hL'_lo : ∀ z ∈ Set.Icc z1 z2, mL * dz ≤ Lam' z)
    (hL''_nn : ∀ z ∈ Set.Icc z1 z2, 0 ≤ Lam'' z)
    {A Aw Az Awz : ℝ → ℝ → ℂ}
    (hA_cont : ContinuousOn (Function.uncurry A) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2))
    (hAw_cont : ContinuousOn (Function.uncurry Aw) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2))
    (hAw : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun x => A x z) (Aw w z) w)
    (hAz : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun y => A w y) (Az w z) z)
    (hAwz : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun y => Aw w y) (Awz w z) z)
    (hAz_c : ∀ w ∈ Set.Icc w1 w2, ContinuousOn (fun y => Az w y) (Set.Icc z1 z2))
    (hAwz_c : ∀ w ∈ Set.Icc w1 w2, ContinuousOn (fun y => Awz w y) (Set.Icc z1 z2))
    (hA_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖A w z‖ ≤ M0)
    (hAw_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Aw w z‖ ≤ Mw)
    (hAz_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Az w z‖ ≤ Mz)
    (hAwz_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Awz w z‖ ≤ Mwz) :
    ‖∫ z in z1..z2, ∫ w in w1..w2, A w z * Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I)‖ ≤
      16 * dw * dz * (2 * M0 + Mz * Lz) + 4 * dw * dz * (2 * Mw * Lw + Mwz * Lw * Lz) := by
  have hdw_pos : 0 < dw := by rw [hdw]; positivity
  have hdz_pos : 0 < dz := by rw [hdz]; positivity
  have hdw_sq : lam * mP * dw ^ 2 = 1 := by
    have h1 : dw ^ 2 = (lam * mP)⁻¹ := by
      rw [hdw, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [h1]
    exact mul_inv_cancel₀ (by positivity)
  have hdz_sq : cP * mL * dz ^ 2 = 1 := by
    have h1 : dz ^ 2 = (cP * mL)⁻¹ := by
      rw [hdz, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [h1]
    exact mul_inv_cancel₀ (by positivity)
  have hP'_pos : ∀ w ∈ Set.Icc w1 w2, 0 < Psi' w := fun w hw =>
    lt_of_lt_of_le (mul_pos hmP (by linarith only [hw.1, hw0_lo, hdw_pos])) (hP'_lo w hw)
  have hL_pos : ∀ z ∈ Set.Icc z1 z2, 0 < Lam z := fun z hz => lt_of_lt_of_le hlam (hL_lo z hz)
  have hL'_pos : ∀ z ∈ Set.Icc z1 z2, 0 < Lam' z := fun z hz =>
    lt_of_lt_of_le (mul_pos hmL hdz_pos) (hL'_lo z hz)
  have hPc : ContinuousOn Psi (Set.Icc w1 w2) := fun w hw => (hP w hw).continuousAt.continuousWithinAt
  have hP'c : ContinuousOn Psi' (Set.Icc w1 w2) := fun w hw => (hP' w hw).continuousAt.continuousWithinAt
  have hLc : ContinuousOn Lam (Set.Icc z1 z2) := fun z hz => (hL z hz).continuousAt.continuousWithinAt
  have hL'c : ContinuousOn Lam' (Set.Icc z1 z2) := fun z hz => (hL' z hz).continuousAt.continuousWithinAt
  have hz_vdc : ∀ (w : ℝ), w ∈ Set.Icc w1 w2 →
      ∀ (g g' : ℝ → ℂ) (G0 G1 : ℝ), 0 ≤ G0 → 0 ≤ G1 →
        (∀ z ∈ Set.Icc z1 z2, HasDerivAt g (g' z) z) →
        ContinuousOn g' (Set.Icc z1 z2) →
        (∀ z ∈ Set.Icc z1 z2, ‖g z‖ ≤ G0) →
        (∀ z ∈ Set.Icc z1 z2, ‖g' z‖ ≤ G1) →
        ‖∫ z in z1..z2, (g z / (Lam z : ℂ)) * Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I)‖ ≤
          4 * dz / lam * (2 * G0 + G1 * Lz) := by
    intro w hw g g' G0 G1 hG0 hG1 hg hg'c hg0 hg1
    let μz : ℝ := cP * mL * dz
    have hμz_pos : 0 < μz := by positivity
    have hμz_inv : 4 / μz = 4 * dz := by
      dsimp only [μz]
      field_simp [hμz_pos.ne']
      nlinarith only [hdz_sq]
    let h : ℝ → ℂ := fun z => g z / (Lam z : ℂ)
    let h' : ℝ → ℂ := fun z => g' z / (Lam z : ℂ) - g z * (Lam' z : ℂ) / (Lam z : ℂ) ^ 2
    have hh : ∀ z ∈ Set.Icc z1 z2, HasDerivAt h (h' z) z := fun z hz => by
      have hLzC : (Lam z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL_pos z hz).ne'
      have hd := (hg z hz).div (hL z hz).ofReal_comp hLzC
      refine hd.congr_deriv ?_
      dsimp only [h']
      field_simp [hLzC]
    have hgc : ContinuousOn g (Set.Icc z1 z2) := fun z hz => (hg z hz).continuousAt.continuousWithinAt
    have hLz_ne : ∀ z ∈ Set.Icc z1 z2, (Lam z : ℂ) ≠ 0 := fun z hz =>
      Complex.ofReal_ne_zero.mpr (hL_pos z hz).ne'
    have hh'c : ContinuousOn h' (Set.Icc z1 z2) :=
      (hg'c.div (Complex.continuous_ofReal.comp_continuousOn hLc) hLz_ne).sub
        ((hgc.mul (Complex.continuous_ofReal.comp_continuousOn hL'c)).div
          ((Complex.continuous_ofReal.comp_continuousOn hLc).pow 2)
          (fun z hz => pow_ne_zero 2 (hLz_ne z hz)))
    have hPw_pos : 0 < Psi w := lt_of_lt_of_le hcP (hP_lo w hw)
    have hvdc := weighted_vanDerCorput_first_deriv hz12 hμz_pos
      (fun z hz => (hL z hz).mul_const (Psi w))
      (fun z hz => (hL' z hz).mul_const (Psi w))
      (hL''c.mul continuousOn_const)
      (Or.inl fun z hz => mul_nonneg (hL''_nn z hz) hPw_pos.le)
      (fun z hz => by
        dsimp only [μz]
        rw [abs_of_pos (mul_pos (hL'_pos z hz) hPw_pos)]
        have h3 := mul_le_mul (hL'_lo z hz) (hP_lo w hw) hcP.le (hL'_pos z hz).le
        linarith only [h3])
      hh hh'c
    rw [hμz_inv] at hvdc
    have hgb : ‖h z2‖ ≤ G0 / lam := by
      dsimp only [h]
      have hz2m : z2 ∈ Set.Icc z1 z2 := Set.right_mem_Icc.mpr hz12
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hL_pos z2 hz2m)]
      exact div_le_div₀ hG0 (hg0 z2 hz2m) hlam (hL_lo z2 hz2m)
    have hint_h' : ∫ z in z1..z2, ‖h' z‖ ≤ (G1 * Lz + G0) / lam := by
      have hmono : ∫ z in z1..z2, ‖h' z‖ ≤
          ∫ z in z1..z2, (G1 / lam + G0 * (Lam' z / Lam z ^ 2)) := by
        refine intervalIntegral.integral_mono_on hz12
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hz12).mpr hh'c.norm.integrableOn_Icc)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hz12).mpr
            (continuousOn_const.add (continuousOn_const.mul
              (hL'c.div (hLc.pow 2) fun z hz => pow_ne_zero 2 (hL_pos z hz).ne'))).integrableOn_Icc)
          fun z hz => ?_
        dsimp only [h']
        calc ‖g' z / (Lam z : ℂ) - g z * (Lam' z : ℂ) / (Lam z : ℂ) ^ 2‖
            ≤ ‖g' z / (Lam z : ℂ)‖ + ‖g z * (Lam' z : ℂ) / (Lam z : ℂ) ^ 2‖ := norm_sub_le _ _
          _ ≤ G1 / lam + G0 * (Lam' z / Lam z ^ 2) := by
              refine add_le_add ?_ ?_
              · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hL_pos z hz)]
                exact div_le_div₀ hG1 (hg1 z hz) hlam (hL_lo z hz)
              · rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hL'_pos z hz), abs_of_pos (hL_pos z hz),
                  mul_div_assoc]
                exact mul_le_mul_of_nonneg_right (hg0 z hz) (div_nonneg (hL'_pos z hz).le (sq_nonneg _))
      have hftc : ∫ z in z1..z2, Lam' z / Lam z ^ 2 = (Lam z1)⁻¹ - (Lam z2)⁻¹ := by
        have hd : ∀ z ∈ Set.uIcc z1 z2, HasDerivAt (fun y => -(Lam y)⁻¹) (Lam' z / Lam z ^ 2) z := by
          intro z hz
          rw [Set.uIcc_of_le hz12] at hz
          convert ((hL z hz).inv (hL_pos z hz).ne').neg using 1
          simp [div_eq_mul_inv]
        have hi : IntervalIntegrable (fun z => Lam' z / Lam z ^ 2) volume z1 z2 :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hz12).mpr
            (hL'c.div (hLc.pow 2) fun z hz => pow_ne_zero 2 (hL_pos z hz).ne').integrableOn_Icc
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring
      have heval : ∫ z in z1..z2, (G1 / lam + G0 * (Lam' z / Lam z ^ 2)) =
          (G1 / lam) * (z2 - z1) + G0 * ((Lam z1)⁻¹ - (Lam z2)⁻¹) := by
        have hi2 : IntervalIntegrable (fun z => G0 * (Lam' z / Lam z ^ 2)) volume z1 z2 :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hz12).mpr
            (hL'c.div (hLc.pow 2) fun z hz => pow_ne_zero 2 (hL_pos z hz).ne').integrableOn_Icc).const_mul G0
        rw [intervalIntegral.integral_add intervalIntegrable_const hi2, intervalIntegral.integral_const,
          smul_eq_mul, intervalIntegral.integral_const_mul, hftc, mul_comm (z2 - z1)]
      have hlam_inv : (Lam z1)⁻¹ - (Lam z2)⁻¹ ≤ lam⁻¹ := by
        have h1 : (Lam z1)⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam (hL_lo z1 (Set.left_mem_Icc.mpr hz12))
        have h2 : 0 ≤ (Lam z2)⁻¹ := inv_nonneg.mpr (hL_pos z2 (Set.right_mem_Icc.mpr hz12)).le
        linarith only [h1, h2]
      calc ∫ z in z1..z2, ‖h' z‖
          ≤ (G1 / lam) * (z2 - z1) + G0 * ((Lam z1)⁻¹ - (Lam z2)⁻¹) := hmono.trans_eq heval
        _ ≤ (G1 / lam) * Lz + G0 * lam⁻¹ := add_le_add
            (mul_le_mul_of_nonneg_left hLz (by positivity)) (mul_le_mul_of_nonneg_left hlam_inv hG0)
        _ = (G1 * Lz + G0) / lam := by ring
    calc ‖∫ z in z1..z2, h z * Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I)‖
        ≤ 4 * dz * (‖h z2‖ + ∫ z in z1..z2, ‖h' z‖) := hvdc
      _ ≤ 4 * dz * (G0 / lam + (G1 * Lz + G0) / lam) :=
          mul_le_mul_of_nonneg_left (add_le_add hgb hint_h') (by positivity)
      _ = 4 * dz / lam * (2 * G0 + G1 * Lz) := by ring
  have hP'C : ∀ w ∈ Set.Icc w1 w2, (Psi' w : ℂ) ≠ 0 := fun w hw =>
    Complex.ofReal_ne_zero.mpr (hP'_pos w hw).ne'
  have hLzC : ∀ z ∈ Set.Icc z1 z2, (Lam z : ℂ) ≠ 0 := fun z hz =>
    Complex.ofReal_ne_zero.mpr (hL_pos z hz).ne'
  let K1 : ℝ → ℝ → ℂ := fun w z =>
    (Complex.I * (Psi' w : ℂ))⁻¹ * (Aw w z / (Lam z : ℂ)) *
      Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I)
  let K2 : ℝ → ℝ → ℂ := fun w z =>
    (Psi'' w : ℂ) / (Complex.I * (Psi' w : ℂ) ^ 2) * (A w z / (Lam z : ℂ)) *
      Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I)
  have h_ibp_w : ∀ z ∈ Set.Icc z1 z2,
      ∫ w in w1..w2, A w z * Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I) =
        ((Complex.I * (Psi' w2 : ℂ))⁻¹ * (A w2 z / (Lam z : ℂ)) *
            Complex.exp (((Lam z * Psi w2 : ℝ) : ℂ) * Complex.I) -
         (Complex.I * (Psi' w1 : ℂ))⁻¹ * (A w1 z / (Lam z : ℂ)) *
            Complex.exp (((Lam z * Psi w1 : ℝ) : ℂ) * Complex.I)) -
        (∫ w in w1..w2, K1 w z) + (∫ w in w1..w2, K2 w z) := by
    intro z hz
    let u : ℝ → ℂ := fun w => A w z / (Complex.I * (Lam z : ℂ) * (Psi' w : ℂ))
    let u' : ℝ → ℂ := fun w =>
      (Complex.I * (Psi' w : ℂ))⁻¹ * (Aw w z / (Lam z : ℂ)) -
      (Psi'' w : ℂ) / (Complex.I * (Psi' w : ℂ) ^ 2) * (A w z / (Lam z : ℂ))
    let v : ℝ → ℂ := fun w => Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I)
    let v' : ℝ → ℂ := fun w => Complex.I * (Lam z : ℂ) * (Psi' w : ℂ) * v w
    have hLz := hLzC z hz
    have hu : ∀ w ∈ Set.uIcc w1 w2, HasDerivAt u (u' w) w := fun w hw => by
      rw [Set.uIcc_of_le hw12] at hw
      have hPw := hP'C w hw
      have hd_den : HasDerivAt (fun x => Complex.I * (Lam z : ℂ) * (Psi' x : ℂ))
          (Complex.I * (Lam z : ℂ) * (Psi'' w : ℂ)) w :=
        (hP' w hw).ofReal_comp.const_mul (Complex.I * (Lam z : ℂ))
      have hd := (hAw w hw z hz).div hd_den (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hLz) hPw)
      refine hd.congr_deriv ?_
      dsimp only [u']; field_simp [Complex.I_ne_zero, hLz, hPw]
    have hv : ∀ w ∈ Set.uIcc w1 w2, HasDerivAt v (v' w) w := fun w hw => by
      rw [Set.uIcc_of_le hw12] at hw
      have h1 : HasDerivAt (fun x => ((Lam z * Psi x : ℝ) : ℂ) * Complex.I)
          (((Lam z * Psi' w : ℝ) : ℂ) * Complex.I) w :=
        ((hP w hw).const_mul (Lam z)).ofReal_comp.mul_const Complex.I
      convert h1.cexp using 1
      dsimp only [v', v]; push_cast; ring
    have hAc_z : ContinuousOn (fun w => A w z) (Set.Icc w1 w2) :=
      hA_cont.comp (continuousOn_id.prodMk continuousOn_const) fun w hw => ⟨hw, hz⟩
    have hAwc_z : ContinuousOn (fun w => Aw w z) (Set.Icc w1 w2) :=
      hAw_cont.comp (continuousOn_id.prodMk continuousOn_const) fun w hw => ⟨hw, hz⟩
    have hvc : ContinuousOn v (Set.Icc w1 w2) :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hPc)).mul continuousOn_const)
    have hK1z_c : ContinuousOn (fun w => (Complex.I * (Psi' w : ℂ))⁻¹ * (Aw w z / (Lam z : ℂ))) (Set.Icc w1 w2) :=
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hP'c)).inv₀
        fun w hw => mul_ne_zero Complex.I_ne_zero (hP'C w hw)).mul (hAwc_z.div_const _)
    have hK2z_c : ContinuousOn (fun w => (Psi'' w : ℂ) / (Complex.I * (Psi' w : ℂ) ^ 2) * (A w z / (Lam z : ℂ)))
        (Set.Icc w1 w2) :=
      ((Complex.continuous_ofReal.comp_continuousOn hP''c).div
        (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hP'c).pow 2))
        fun w hw => mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (hP'C w hw))).mul (hAc_z.div_const _)
    have hu1_int : IntervalIntegrable (fun w => K1 w z) volume w1 w2 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hw12).mpr (hK1z_c.mul hvc).integrableOn_Icc
    have hu2_int : IntervalIntegrable (fun w => K2 w z) volume w1 w2 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hw12).mpr (hK2z_c.mul hvc).integrableOn_Icc
    have hu'_int : IntervalIntegrable u' volume w1 w2 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hw12).mpr (hK1z_c.sub hK2z_c).integrableOn_Icc
    have hv'_int : IntervalIntegrable v' volume w1 w2 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hw12).mpr
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hP'c)).mul hvc).integrableOn_Icc
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hlhs : ∫ w in w1..w2, u w * v' w = ∫ w in w1..w2, A w z * v w := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hw12] at hw
      dsimp only [u, v']
      rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hLz) (hP'C w hw))]
    rw [hlhs] at hibp
    have hrhs_split : ∫ w in w1..w2, u' w * v w =
        (∫ w in w1..w2, K1 w z) - (∫ w in w1..w2, K2 w z) := by
      rw [← intervalIntegral.integral_sub hu1_int hu2_int]
      refine intervalIntegral.integral_congr fun w _ => ?_
      dsimp only [u', K1, K2, v]; ring
    rw [hibp, hrhs_split]
    have hb1 : u w1 * v w1 = (Complex.I * (Psi' w1 : ℂ))⁻¹ * (A w1 z / (Lam z : ℂ)) * v w1 := by
      dsimp only [u]; field_simp [Complex.I_ne_zero, hLz, hP'C w1 (Set.left_mem_Icc.mpr hw12)]
    have hb2 : u w2 * v w2 = (Complex.I * (Psi' w2 : ℂ))⁻¹ * (A w2 z / (Lam z : ℂ)) * v w2 := by
      dsimp only [u]; field_simp [Complex.I_ne_zero, hLz, hP'C w2 (Set.right_mem_Icc.mpr hw12)]
    rw [hb1, hb2]; ring
  have hLc_S : ContinuousOn (fun p : ℝ × ℝ => Lam p.2) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2) :=
    hLc.comp continuous_snd.continuousOn fun _ hp => hp.2
  have hPc_S : ContinuousOn (fun p : ℝ × ℝ => Psi p.1) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2) :=
    hPc.comp continuous_fst.continuousOn fun _ hp => hp.1
  have hP'c_S : ContinuousOn (fun p : ℝ × ℝ => Psi' p.1) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2) :=
    hP'c.comp continuous_fst.continuousOn fun _ hp => hp.1
  have hP''c_S : ContinuousOn (fun p : ℝ × ℝ => Psi'' p.1) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2) :=
    hP''c.comp continuous_fst.continuousOn fun _ hp => hp.1
  have hexp_c : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (((Lam p.2 * Psi p.1 : ℝ) : ℂ) * Complex.I))
      (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2) :=
    Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (hLc_S.mul hPc_S)).mul continuousOn_const)
  have hK1c : ContinuousOn (Function.uncurry K1) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2) :=
    (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hP'c_S)).inv₀
        fun p hp => mul_ne_zero Complex.I_ne_zero (hP'C p.1 hp.1)).mul
      (hAw_cont.div (Complex.continuous_ofReal.comp_continuousOn hLc_S)
        fun p hp => hLzC p.2 hp.2)).mul hexp_c
  have hK2c : ContinuousOn (Function.uncurry K2) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2) :=
    (((Complex.continuous_ofReal.comp_continuousOn hP''c_S).div
        (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hP'c_S).pow 2))
        fun p hp => mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (hP'C p.1 hp.1))).mul
      (hA_cont.div (Complex.continuous_ofReal.comp_continuousOn hLc_S)
        fun p hp => hLzC p.2 hp.2)).mul hexp_c
  have hB_int : ∀ w ∈ Set.Icc w1 w2, IntervalIntegrable
      (fun z => (Complex.I * (Psi' w : ℂ))⁻¹ * (A w z / (Lam z : ℂ)) *
        Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I)) volume z1 z2 := by
    intro w hw
    have hAwc : ContinuousOn (fun z => A w z) (Set.Icc z1 z2) :=
      hA_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hw, hz⟩
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hz12).mpr
      ((continuousOn_const.mul (hAwc.div (Complex.continuous_ofReal.comp_continuousOn hLc) hLzC)).mul
        (Complex.continuous_exp.comp_continuousOn
          ((Complex.continuous_ofReal.comp_continuousOn (hLc.mul continuousOn_const)).mul
            continuousOn_const))).integrableOn_Icc
  have hI1_int : IntervalIntegrable (fun z => ∫ w in w1..w2, K1 w z) volume z1 z2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hz12).mpr
      (continuousOn_intervalIntegral_right hw12 hK1c).integrableOn_Icc
  have hI2_int : IntervalIntegrable (fun z => ∫ w in w1..w2, K2 w z) volume z1 z2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hz12).mpr
      (continuousOn_intervalIntegral_right hw12 hK2c).integrableOn_Icc
  have hrewrite : ∫ z in z1..z2, ∫ w in w1..w2, A w z * Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I) =
      ((∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * (A w2 z / (Lam z : ℂ)) *
            Complex.exp (((Lam z * Psi w2 : ℝ) : ℂ) * Complex.I)) -
       (∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * (A w1 z / (Lam z : ℂ)) *
            Complex.exp (((Lam z * Psi w1 : ℝ) : ℂ) * Complex.I))) -
      (∫ w in w1..w2, ∫ z in z1..z2, K1 w z) +
      (∫ w in w1..w2, ∫ z in z1..z2, K2 w z) := by
    have hcongr : ∫ z in z1..z2, ∫ w in w1..w2, A w z * Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I) =
        ∫ z in z1..z2,
          (((Complex.I * (Psi' w2 : ℂ))⁻¹ * (A w2 z / (Lam z : ℂ)) *
              Complex.exp (((Lam z * Psi w2 : ℝ) : ℂ) * Complex.I) -
            (Complex.I * (Psi' w1 : ℂ))⁻¹ * (A w1 z / (Lam z : ℂ)) *
              Complex.exp (((Lam z * Psi w1 : ℝ) : ℂ) * Complex.I)) -
           (∫ w in w1..w2, K1 w z) + (∫ w in w1..w2, K2 w z)) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hz12] at hz; exact h_ibp_w z hz
    have hB1 := hB_int w1 (Set.left_mem_Icc.mpr hw12)
    have hB2 := hB_int w2 (Set.right_mem_Icc.mpr hw12)
    rw [hcongr, intervalIntegral.integral_add ((hB2.sub hB1).sub hI1_int) hI2_int,
      intervalIntegral.integral_sub (hB2.sub hB1) hI1_int, intervalIntegral.integral_sub hB2 hB1,
      intervalIntegral_swap_of_continuousOn hw12 hz12 hK1c,
      intervalIntegral_swap_of_continuousOn hw12 hz12 hK2c]
  rw [hrewrite]
  have hP'_w1_ge : mP * dw ≤ Psi' w1 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hw0_lo]) hmP.le).trans (hP'_lo w1 (Set.left_mem_Icc.mpr hw12))
  have hP'_w2_ge : mP * dw ≤ Psi' w2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hw0_lo, hw12]) hmP.le).trans (hP'_lo w2 (Set.right_mem_Icc.mpr hw12))
  have hdw_eq : (mP * dw * lam)⁻¹ = dw := by
    field_simp [hmP.ne', hdw_pos.ne', hlam.ne']
    nlinarith only [hdw_sq]
  have hbd_B : ∀ w ∈ Set.Icc w1 w2, mP * dw ≤ Psi' w →
      ‖∫ z in z1..z2, (Complex.I * (Psi' w : ℂ))⁻¹ * (A w z / (Lam z : ℂ)) *
          Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I)‖ ≤
        4 * dw * dz * (2 * M0 + Mz * Lz) := by
    intro w hw hP'w
    have hfac : ∫ z in z1..z2, (Complex.I * (Psi' w : ℂ))⁻¹ * (A w z / (Lam z : ℂ)) *
          Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I) =
        (Complex.I * (Psi' w : ℂ))⁻¹ * ∫ z in z1..z2, (A w z / (Lam z : ℂ)) *
          Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => by ring
    rw [hfac, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hP'_pos w hw)]
    have hinv : (Psi' w)⁻¹ ≤ (mP * dw)⁻¹ := inv_anti₀ (mul_pos hmP hdw_pos) hP'w
    have hv := hz_vdc w hw (fun z => A w z) (fun z => Az w z) M0 Mz hM0 hMz
      (fun z hz => hAz w hw z hz) (hAz_c w hw) (fun z hz => hA_bd w hw z hz) (fun z hz => hAz_bd w hw z hz)
    calc (Psi' w)⁻¹ * ‖∫ z in z1..z2, (A w z / (Lam z : ℂ)) * Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I)‖
        ≤ (mP * dw)⁻¹ * (4 * dz / lam * (2 * M0 + Mz * Lz)) := mul_le_mul hinv hv (norm_nonneg _) (by positivity)
      _ = 4 * (mP * dw * lam)⁻¹ * dz * (2 * M0 + Mz * Lz) := by ring
      _ = 4 * dw * dz * (2 * M0 + Mz * Lz) := by rw [hdw_eq]
  have hB1_bd := hbd_B w1 (Set.left_mem_Icc.mpr hw12) hP'_w1_ge
  have hB2_bd := hbd_B w2 (Set.right_mem_Icc.mpr hw12) hP'_w2_ge
  have hK1_bd : ‖∫ w in w1..w2, ∫ z in z1..z2, K1 w z‖ ≤
      4 * dw * dz * (2 * Mw * Lw + Mwz * Lw * Lz) := by
    have hpt : ∀ w ∈ Set.Icc w1 w2,
        ‖∫ z in z1..z2, K1 w z‖ ≤ (Psi' w)⁻¹ * (4 * dz / lam * (2 * Mw + Mwz * Lz)) := by
      intro w hw
      have hfac : ∫ z in z1..z2, K1 w z = (Complex.I * (Psi' w : ℂ))⁻¹ *
          ∫ z in z1..z2, (Aw w z / (Lam z : ℂ)) * Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun z _ => by dsimp only [K1]; ring
      rw [hfac, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hP'_pos w hw)]
      exact mul_le_mul_of_nonneg_left
        (hz_vdc w hw (fun z => Aw w z) (fun z => Awz w z) Mw Mwz hMw hMwz
          (fun z hz => hAwz w hw z hz) (hAwz_c w hw)
          (fun z hz => hAw_bd w hw z hz) (fun z hz => hAwz_bd w hw z hz))
        (inv_nonneg.mpr (hP'_pos w hw).le)
    have hinner_int : IntervalIntegrable (fun w => ‖∫ z in z1..z2, K1 w z‖) volume w1 w2 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hw12).mpr
        (continuousOn_intervalIntegral_left hz12 hK1c).norm.integrableOn_Icc
    have hmPw_cont : ContinuousOn (fun w : ℝ => (mP * (w - w0))⁻¹) (Set.Icc w1 w2) :=
      ((continuous_id.sub continuous_const).const_mul mP).continuousOn.inv₀ fun w hw => by
        dsimp only [Pi.sub_apply, id_eq]
        exact mul_ne_zero hmP.ne' (by linarith only [hw.1, hw0_lo, hdw_pos])
    have hrhs_int : IntervalIntegrable (fun w => (mP * (w - w0))⁻¹ * (4 * dz / lam * (2 * Mw + Mwz * Lz)))
        volume w1 w2 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hw12).mpr
        (hmPw_cont.mul continuousOn_const).integrableOn_Icc
    have hlog_int : ∫ w in w1..w2, (mP * (w - w0))⁻¹ ≤ mP⁻¹ * (Lw / dw) := by
      have hd : ∀ w ∈ Set.uIcc w1 w2, HasDerivAt (fun x => mP⁻¹ * Real.log (x - w0)) (mP * (w - w0))⁻¹ w := by
        intro w hw
        rw [Set.uIcc_of_le hw12] at hw
        have hpos : 0 < w - w0 := by linarith only [hw.1, hw0_lo, hdw_pos]
        refine ((((hasDerivAt_id' w).sub_const w0).log hpos.ne').const_mul mP⁻¹).congr_deriv ?_
        field_simp [hmP.ne', hpos.ne']
      have hi : IntervalIntegrable (fun w => (mP * (w - w0))⁻¹) volume w1 w2 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hw12).mpr hmPw_cont.integrableOn_Icc
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, ← mul_sub]
      have h1pos : 0 < w1 - w0 := by linarith only [hw0_lo, hdw_pos]
      have h2pos : 0 < w2 - w0 := by linarith only [hw0_lo, hw12, hdw_pos]
      rw [← Real.log_div h2pos.ne' h1pos.ne']
      have hle1 : (w2 - w0) / (w1 - w0) ≤ Lw / dw :=
        div_le_div₀ hLw_pos.le hw2_hi hdw_pos (by linarith only [hw0_lo])
      have hlog_le : Real.log ((w2 - w0) / (w1 - w0)) ≤ Lw / dw := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos h2pos h1pos)
        linarith only [h1, hle1]
      exact mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hmP.le)
    calc ‖∫ w in w1..w2, ∫ z in z1..z2, K1 w z‖
        ≤ ∫ w in w1..w2, ‖∫ z in z1..z2, K1 w z‖ := intervalIntegral.norm_integral_le_integral_norm hw12
      _ ≤ ∫ w in w1..w2, (mP * (w - w0))⁻¹ * (4 * dz / lam * (2 * Mw + Mwz * Lz)) := by
          refine intervalIntegral.integral_mono_on hw12 hinner_int hrhs_int fun w hw => ?_
          have hinv : (Psi' w)⁻¹ ≤ (mP * (w - w0))⁻¹ :=
            inv_anti₀ (mul_pos hmP (by linarith only [hw.1, hw0_lo, hdw_pos])) (hP'_lo w hw)
          exact (hpt w hw).trans (mul_le_mul_of_nonneg_right hinv (by positivity))
      _ = (∫ w in w1..w2, (mP * (w - w0))⁻¹) * (4 * dz / lam * (2 * Mw + Mwz * Lz)) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ (mP⁻¹ * (Lw / dw)) * (4 * dz / lam * (2 * Mw + Mwz * Lz)) :=
          mul_le_mul_of_nonneg_right hlog_int (by positivity)
      _ = 4 * (mP * dw * lam)⁻¹ * dz * (2 * Mw * Lw + Mwz * Lw * Lz) := by ring
      _ = 4 * dw * dz * (2 * Mw * Lw + Mwz * Lw * Lz) := by rw [hdw_eq]
  have hK2_bd : ‖∫ w in w1..w2, ∫ z in z1..z2, K2 w z‖ ≤
      4 * dw * dz * (2 * M0 + Mz * Lz) := by
    have hpt : ∀ w ∈ Set.Icc w1 w2,
        ‖∫ z in z1..z2, K2 w z‖ ≤ (Psi'' w / Psi' w ^ 2) * (4 * dz / lam * (2 * M0 + Mz * Lz)) := by
      intro w hw
      have hfac : ∫ z in z1..z2, K2 w z = ((Psi'' w : ℂ) / (Complex.I * (Psi' w : ℂ) ^ 2)) *
          ∫ z in z1..z2, (A w z / (Lam z : ℂ)) * Complex.exp (((Lam z * Psi w : ℝ) : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun z _ => by dsimp only [K2]; ring
      rw [hfac, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hP''_nn w hw), abs_of_pos (hP'_pos w hw)]
      exact mul_le_mul_of_nonneg_left
        (hz_vdc w hw (fun z => A w z) (fun z => Az w z) M0 Mz hM0 hMz
          (fun z hz => hAz w hw z hz) (hAz_c w hw)
          (fun z hz => hA_bd w hw z hz) (fun z hz => hAz_bd w hw z hz))
        (div_nonneg (hP''_nn w hw) (sq_nonneg _))
    have hinner_int : IntervalIntegrable (fun w => ‖∫ z in z1..z2, K2 w z‖) volume w1 w2 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hw12).mpr
        (continuousOn_intervalIntegral_left hz12 hK2c).norm.integrableOn_Icc
    have hrhs_int : IntervalIntegrable
        (fun w => (Psi'' w / Psi' w ^ 2) * (4 * dz / lam * (2 * M0 + Mz * Lz))) volume w1 w2 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hw12).mpr
        ((hP''c.div (hP'c.pow 2) fun w hw => pow_ne_zero 2 (hP'_pos w hw).ne').mul
          continuousOn_const).integrableOn_Icc
    have hftc : ∫ w in w1..w2, Psi'' w / Psi' w ^ 2 ≤ (mP * dw)⁻¹ := by
      have hd : ∀ w ∈ Set.uIcc w1 w2, HasDerivAt (fun x => -(Psi' x)⁻¹) (Psi'' w / Psi' w ^ 2) w := by
        intro w hw
        rw [Set.uIcc_of_le hw12] at hw
        convert ((hP' w hw).inv (hP'_pos w hw).ne').neg using 1
        simp [div_eq_mul_inv]
      have hi : IntervalIntegrable (fun w => Psi'' w / Psi' w ^ 2) volume w1 w2 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hw12).mpr
          (hP''c.div (hP'c.pow 2) fun w hw => pow_ne_zero 2 (hP'_pos w hw).ne').integrableOn_Icc
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      have h1 : (Psi' w1)⁻¹ ≤ (mP * dw)⁻¹ := inv_anti₀ (mul_pos hmP hdw_pos) hP'_w1_ge
      have h2 : 0 ≤ (Psi' w2)⁻¹ := inv_nonneg.mpr (hP'_pos w2 (Set.right_mem_Icc.mpr hw12)).le
      linarith only [h1, h2]
    calc ‖∫ w in w1..w2, ∫ z in z1..z2, K2 w z‖
        ≤ ∫ w in w1..w2, ‖∫ z in z1..z2, K2 w z‖ := intervalIntegral.norm_integral_le_integral_norm hw12
      _ ≤ ∫ w in w1..w2, (Psi'' w / Psi' w ^ 2) * (4 * dz / lam * (2 * M0 + Mz * Lz)) :=
          intervalIntegral.integral_mono_on hw12 hinner_int hrhs_int hpt
      _ = (∫ w in w1..w2, Psi'' w / Psi' w ^ 2) * (4 * dz / lam * (2 * M0 + Mz * Lz)) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ (mP * dw)⁻¹ * (4 * dz / lam * (2 * M0 + Mz * Lz)) := mul_le_mul_of_nonneg_right hftc (by positivity)
      _ = 4 * (mP * dw * lam)⁻¹ * dz * (2 * M0 + Mz * Lz) := by ring
      _ = 4 * dw * dz * (2 * M0 + Mz * Lz) := by rw [hdw_eq]
  have htri : ‖((∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * (A w2 z / (Lam z : ℂ)) *
          Complex.exp (((Lam z * Psi w2 : ℝ) : ℂ) * Complex.I)) -
      (∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * (A w1 z / (Lam z : ℂ)) *
          Complex.exp (((Lam z * Psi w1 : ℝ) : ℂ) * Complex.I))) -
      (∫ w in w1..w2, ∫ z in z1..z2, K1 w z) +
      (∫ w in w1..w2, ∫ z in z1..z2, K2 w z)‖ ≤
      ‖∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * (A w2 z / (Lam z : ℂ)) *
          Complex.exp (((Lam z * Psi w2 : ℝ) : ℂ) * Complex.I)‖ +
      ‖∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * (A w1 z / (Lam z : ℂ)) *
          Complex.exp (((Lam z * Psi w1 : ℝ) : ℂ) * Complex.I)‖ +
      ‖∫ w in w1..w2, ∫ z in z1..z2, K1 w z‖ +
      ‖∫ w in w1..w2, ∫ z in z1..z2, K2 w z‖ := by
    have h1 := norm_add_le
      (((∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * (A w2 z / (Lam z : ℂ)) *
            Complex.exp (((Lam z * Psi w2 : ℝ) : ℂ) * Complex.I)) -
        (∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * (A w1 z / (Lam z : ℂ)) *
            Complex.exp (((Lam z * Psi w1 : ℝ) : ℂ) * Complex.I))) -
        (∫ w in w1..w2, ∫ z in z1..z2, K1 w z))
      (∫ w in w1..w2, ∫ z in z1..z2, K2 w z)
    have h2 := norm_sub_le
      ((∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * (A w2 z / (Lam z : ℂ)) *
            Complex.exp (((Lam z * Psi w2 : ℝ) : ℂ) * Complex.I)) -
       (∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * (A w1 z / (Lam z : ℂ)) *
            Complex.exp (((Lam z * Psi w1 : ℝ) : ℂ) * Complex.I)))
      (∫ w in w1..w2, ∫ z in z1..z2, K1 w z)
    have h3 := norm_sub_le
      (∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * (A w2 z / (Lam z : ℂ)) *
            Complex.exp (((Lam z * Psi w2 : ℝ) : ℂ) * Complex.I))
      (∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * (A w1 z / (Lam z : ℂ)) *
            Complex.exp (((Lam z * Psi w1 : ℝ) : ℂ) * Complex.I))
    linarith only [h1, h2, h3]
  have hnn : 0 ≤ dw * dz * (2 * M0 + Mz * Lz) := by positivity
  linarith only [htri, hB1_bd, hB2_bd, hK1_bd, hK2_bd, hnn]

end

end HeathBrown1979
