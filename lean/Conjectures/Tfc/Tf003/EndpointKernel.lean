import Conjectures.Tfc.Tf004.SolutionRegularityYoung
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

-- Adapted from the original TFC 4.32.1 reference, published in the Goldbach Proofs
-- Apache-2.0 repository (commit 243c7a8980cd5688cb28803d8a461ec88d290945).
-- This port updates the package namespace and checker to 4.36.0.

/-!
# Uniform signed endpoint kernel deviation on the actual unit ball

F034 translates E3a--E3c and the signed-density input to E4 of the existing
alphaN-profile-uniqueness proof. A fixed power majorant follows directly from
weighted AM--GM; this replaces the source's logarithmic majorant without
assuming the desired bound or any uniform bound on the original profiles.
The singular point is discarded only by the actual non-atomic Lebesgue measure.
The Gamma prefactor cancels only in the separately owned normalized equation.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TfcTf000.EndpointKernel

theorem rpow_secant {a theta : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ theta)
    (ht1 : theta ≤ 1) : a ^ theta - 1 ≤ theta * (a - 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted ht (by linarith : 0 ≤ 1 - theta)
    ha (by norm_num : (0 : ℝ) ≤ 1) (by ring : theta + (1 - theta) = 1)
  simp only [Real.one_rpow, mul_one] at h
  nlinarith only [h]

/-- A parameter-linear bound, valid all the way to the fixed majorant d. -/
theorem scalar_deviation {r delta d : ℝ} (hr : 0 < r) (hr2 : r ≤ 2)
    (hd : 0 < d) (hdelta : 0 ≤ delta) (hdd : delta ≤ d) :
    |r ^ (-delta) - 1| ≤ (delta / d) * (r ^ (-d) + 2 ^ d) := by
  have ht : 0 ≤ delta / d := div_nonneg hdelta hd.le
  have ht1 : delta / d ≤ 1 := (div_le_one hd).2 hdd
  have hneg := rpow_secant (Real.rpow_nonneg hr.le (-d)) ht ht1
  have hpos := rpow_secant (Real.rpow_nonneg hr.le d) ht ht1
  have hnexp : -d * (delta / d) = -delta := by field_simp
  have hpexp : d * (delta / d) = delta := by field_simp
  rw [← Real.rpow_mul hr.le, hnexp] at hneg
  rw [← Real.rpow_mul hr.le, hpexp] at hpos
  by_cases hr1 : r ≤ 1
  · have hpow : 1 ≤ r ^ (-delta) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ r ^ (-delta) - 1)]
    have htwo : 0 ≤ (2 : ℝ) ^ d := Real.rpow_nonneg (by norm_num) _
    nlinarith only [hneg, mul_nonneg ht htwo, ht]
  · have hr1' : 1 ≤ r := le_of_lt (lt_of_not_ge hr1)
    have hp : 1 ≤ r ^ delta := Real.one_le_rpow hr1' hdelta
    have hpinv : r ^ (-delta) * r ^ delta = 1 := by
      rw [← Real.rpow_add hr]; simp
    have hn : r ^ (-delta) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hr1' (show -delta ≤ 0 by linarith)
      simpa only [Real.rpow_zero] using this
    have hp0 : 0 ≤ r ^ (-delta) := Real.rpow_nonneg hr.le _
    have hdiff : 1 - r ^ (-delta) ≤ r ^ delta - 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hn)]
    have hrd : r ^ d ≤ (2 : ℝ) ^ d := Real.rpow_le_rpow hr.le hr2 hd.le
    have hn0 : 0 ≤ r ^ (-d) := Real.rpow_nonneg hr.le _
    rw [abs_of_nonpos (by linarith : r ^ (-delta) - 1 ≤ 0)]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hrd), mul_nonneg ht hn0]

def majorant (N : ℕ) (d : ℝ) : Profile N :=
  (Metric.ball 0 2).indicator (fun y => ‖y‖ ^ (-d) + 2 ^ d)

theorem majorant_nonneg (N : ℕ) (d : ℝ) (y : Space N) : 0 ≤ majorant N d y := by
  by_cases hy : y ∈ Metric.ball (0 : Space N) 2
  · simp only [majorant, indicator_of_mem hy]
    positivity
  · simp [majorant, hy]

theorem majorant_measurable (N : ℕ) (d : ℝ) : Measurable (majorant N d) :=
  ((measurable_norm.pow measurable_const).add measurable_const).indicator measurableSet_ball

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

theorem majorant_memLp {N : ℕ} (hN : 1 ≤ N) {d t : ℝ}
    (ht : 0 < t) (hdt : d * t < (N : ℝ)) :
    MemLp (majorant N d) (ENNReal.ofReal t) (lebesgue N) := by
  let B : Set (Space N) := Metric.ball 0 2
  let K : Profile N := B.indicator (fun y => ‖y‖ ^ (-d))
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
  have hsing : d * t < (Module.finrank ℝ (Space N) : ℝ) := by simpa [Space] using hdt
  have hP : IntegrableOn (fun y : Space N => ‖y‖ ^ (-(d * t))) B (lebesgue N) := by
    apply integrableOn_ball_of_norm_le_rpow hdim hsing (C := 1) ?_
      ((measurable_norm.pow measurable_const).aestronglyMeasurable)
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), one_mul]
  have hKpow : Integrable (fun y => ‖K y‖ ^ t) (lebesgue N) := by
    apply (hP.integrable_indicator measurableSet_ball).congr
    filter_upwards [] with y
    by_cases hy : y ∈ B
    · simp only [K, indicator_of_mem hy, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), ← Real.rpow_mul (norm_nonneg y)]
      congr 1
      ring
    · simp [K, hy, Real.zero_rpow ht.ne']
  have hK : MemLp K (ENNReal.ofReal t) (lebesgue N) := by
    apply (integrable_norm_rpow_iff
      (((measurable_norm.pow measurable_const).indicator measurableSet_ball).aestronglyMeasurable)
      (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal ht.le] using hKpow
  have hconst : MemLp (B.indicator (fun _ : Space N => (2 : ℝ) ^ d))
      (ENNReal.ofReal t) (lebesgue N) := by
    exact memLp_indicator_const (μ := lebesgue N) (s := B) (ENNReal.ofReal t)
      (measurableSet_ball.nullMeasurableSet) ((2 : ℝ)^d) (Or.inr measure_ball_lt_top.ne)
  convert hK.add hconst using 1
  funext y
  by_cases hy : y ∈ B <;> simp [majorant, K, B, hy, Pi.add_apply] at *

/-- All points of the closed observation ball are included, including its boundary. -/
theorem deviation_majorized_ae {N : ℕ} (hN : 1 ≤ N) {d delta : ℝ}
    (hd : 0 < d) (hdelta : 0 ≤ delta) (hdd : delta ≤ d)
    {x : Space N} (hx : x ∈ Metric.closedBall (0 : Space N) 1) :
    ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball (0 : Space N) 1 →
      |‖x - y‖ ^ (-delta) - 1| ≤ (delta / d) * majorant N d (x - y) := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    exact ae_iff.mpr (by simp [lebesgue])
  filter_upwards [hne] with y hy hB
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hnorm : ‖x - y‖ < 2 := by
    have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hy' : ‖y‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hB
    have hb := norm_sub_le x y
    linarith
  have hmem : x - y ∈ Metric.ball (0 : Space N) 2 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hnorm
  rw [majorant, indicator_of_mem hmem]
  exact scalar_deviation (norm_pos_iff.mpr hxy) hnorm.le hd hdelta hdd

/-- The constant is finite and independent of the observation point and density. -/
def deviationConstant (N : ℕ) (d t : ℝ) : ℝ :=
  (∫ y, ‖majorant N d y‖ ^ t ∂lebesgue N) ^ (1 / t) / d

theorem deviationConstant_nonneg {N : ℕ} {d t : ℝ} (hd : 0 < d) :
    0 ≤ deviationConstant N d t :=
  div_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _) hd.le

/-- Actual signed density estimate; both integrability and the uniform O(delta)
bound are conclusions. The density need not be uniformly bounded. -/
theorem signed_deviation_bound {N : ℕ} (hN : 1 ≤ N) {d delta t z : ℝ}
    (hd : 0 < d) (hdelta : 0 ≤ delta) (hdd : delta ≤ d)
    (ht : 1 < t) (hz : 1 < z) (hconj : 1 / t + 1 / z = 1)
    (hdt : d * t < (N : ℝ)) {rho : Profile N}
    (hrho : MemLp rho (ENNReal.ofReal z) (lebesgue N))
    (hsupp : ∀ᵐ y ∂lebesgue N, y ∉ Metric.ball (0 : Space N) 1 → rho y = 0)
    {x : Space N} (hx : x ∈ Metric.closedBall (0 : Space N) 1) :
    Integrable (fun y => (‖x - y‖ ^ (-delta) - 1) * rho y) (lebesgue N) ∧
    |∫ y, (‖x - y‖ ^ (-delta) - 1) * rho y ∂lebesgue N| ≤
      deviationConstant N d t * delta *
        (∫ y, ‖rho y‖ ^ z ∂lebesgue N) ^ (1 / z) := by
  have hG := majorant_memLp hN (zero_lt_one.trans ht) hdt
  have hmp := Measure.measurePreserving_sub_left (lebesgue N) x
  have hGx : MemLp (fun y => majorant N d (x - y)) (ENNReal.ofReal t) (lebesgue N) :=
    hG.comp_measurePreserving hmp
  have hHolder : t.HolderConjugate z :=
    Real.holderConjugate_iff.mpr ⟨ht, by simpa only [one_div] using hconj⟩
  obtain ⟨C, hC, hrows⟩ := SolutionRegularity.convolution_rows_bounded ht hz hconj hG hrho
  have hi := (hrows x).1.norm
  have hip : Integrable (fun y => ‖majorant N d (x - y)‖ * ‖rho y‖) (lebesgue N) := by
    simpa only [norm_mul] using hi
  have himaj := hip.const_mul (delta / d)
  have hemeas : Measurable (fun y : Space N => ‖x - y‖ ^ (-delta) - 1) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun y => (‖x - y‖ ^ (-delta) - 1) * rho y) (lebesgue N) :=
    hemeas.aestronglyMeasurable.mul hrho.aestronglyMeasurable
  have hbound : ∀ᵐ y ∂lebesgue N,
      ‖(‖x - y‖ ^ (-delta) - 1) * rho y‖ ≤
        (delta / d) * (‖majorant N d (x - y)‖ * ‖rho y‖) := by
    filter_upwards [deviation_majorized_ae hN hd hdelta hdd hx, hsupp] with y he hs
    by_cases hy : y ∈ Metric.ball (0 : Space N) 1
    · simp only [norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (majorant_nonneg N d (x - y))]
      exact (mul_le_mul_of_nonneg_right (he hy) (abs_nonneg (rho y))).trans_eq (by ring)
    · simp [hs hy]
  have herr := himaj.mono' hmeas hbound
  refine ⟨herr, ?_⟩
  have hHolderBound := integral_mul_norm_le_Lp_mul_Lq hHolder hGx hrho
  have htranslation : (∫ y, ‖majorant N d (x - y)‖ ^ t ∂lebesgue N) =
      ∫ y, ‖majorant N d y‖ ^ t ∂lebesgue N :=
    integral_sub_left_eq_self (fun y => ‖majorant N d y‖ ^ t) (lebesgue N) x
  rw [htranslation] at hHolderBound
  calc
    |∫ y, (‖x - y‖ ^ (-delta) - 1) * rho y ∂lebesgue N| ≤
        ∫ y, ‖(‖x - y‖ ^ (-delta) - 1) * rho y‖ ∂lebesgue N := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun y => (‖x - y‖ ^ (-delta) - 1) * rho y) (μ := lebesgue N)
    _ ≤ ∫ y, (delta / d) * (‖majorant N d (x - y)‖ * ‖rho y‖) ∂lebesgue N :=
      integral_mono_ae herr.norm himaj hbound
    _ = (delta / d) * ∫ y, ‖majorant N d (x - y)‖ * ‖rho y‖ ∂lebesgue N :=
      integral_const_mul _ _
    _ ≤ (delta / d) * ((∫ y, ‖majorant N d y‖ ^ t ∂lebesgue N) ^ (1 / t) *
        (∫ y, ‖rho y‖ ^ z ∂lebesgue N) ^ (1 / z)) :=
      mul_le_mul_of_nonneg_left hHolderBound (div_nonneg hdelta hd.le)
    _ = deviationConstant N d t * delta *
        (∫ y, ‖rho y‖ ^ z ∂lebesgue N) ^ (1 / z) := by
      unfold deviationConstant
      ring

end TfcTf000.EndpointKernel
