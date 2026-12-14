import Conjectures.Tfc.Tf028.CriticalLogLogTruncations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The actual finite logarithmic moment of every finite-energy density

F045 / TF028, original Sections 3--4. Finite nonnegative far pair energy
supplies actual AE Fubini rows. Unit mass produces a row with positive
density weight; division of that actual row and the triangle/log bound
then pay the logarithmic moment. No radiality, height, support or moment
assumption is imposed on the full nonradial density class.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- The true distance-split far logarithm controls the spatial log weight
after translation by any actual point. -/
theorem log_weight_le_translated_far {N : ℕ} (x y : Space N) :
    Real.log (2 + ‖x‖) ≤ Real.log (3 + ‖y‖) + farLogKernel N (x - y) := by
  have htriangle : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  by_cases hd : ‖x - y‖ < 1
  · have hinside : x - y ∈ Metric.ball (0 : Space N) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hd
    have hnotfar : x - y ∉ (Metric.ball (0 : Space N) 1)ᶜ := by
      exact fun h => h hinside
    rw [farLogKernel, indicator_of_notMem hnotfar, add_zero]
    apply Real.log_le_log (by positivity)
    linarith only [htriangle, hd]
  · have hd1 : 1 ≤ ‖x - y‖ := le_of_not_gt hd
    have hfar : x - y ∈ (Metric.ball (0 : Space N) 1)ᶜ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right] using hd
    have hc : 0 < 3 + ‖y‖ := by positivity
    have hd0 : 0 < ‖x - y‖ := zero_lt_one.trans_le hd1
    have hprod : 0 ≤ ‖y‖ * (‖x - y‖ - 1) :=
      mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hd1)
    have hx : 2 + ‖x‖ ≤ (3 + ‖y‖) * ‖x - y‖ := by
      nlinarith only [htriangle, hd1, hprod]
    rw [farLogKernel, indicator_of_mem hfar]
    calc
      Real.log (2 + ‖x‖) ≤ Real.log ((3 + ‖y‖) * ‖x - y‖) :=
        Real.log_le_log (by positivity) hx
      _ = Real.log (3 + ‖y‖) + Real.log ‖x - y‖ := Real.log_mul hc.ne' hd0.ne'

/-- EVERY finite extended-energy competitor has its actual logarithmic
moment. The positive row and all row integrability are conclusions from
the true unit class and its finite nonnegative far pair. -/
theorem DensityClass.finite_log_moment {N : ℕ} {beta : ℝ} {rho : Profile N}
    (hrho : DensityClass N beta rho) (hfinite : FiniteFarEnergy rho) :
    FiniteLogMoment rho := by
  classical
  have hrows : ∀ᵐ y ∂lebesgue N,
      Integrable (fun x => rho x * farLogKernel N (x - y) * rho y) (lebesgue N) := by
    simpa only [AlphaZero.pairIntegrand] using (hrho.far_log_pair_integrable hfinite).prod_left_ae
  have hpositive : ∃ y : Space N, 0 < rho y ∧
      Integrable (fun x => rho x * farLogKernel N (x - y) * rho y) (lebesgue N) := by
    by_contra hnone
    have hzero : rho =ᵐ[lebesgue N] (fun _ => (0 : ℝ)) := by
      filter_upwards [hrho.nonnegative, hrows] with y hy hrow
      have hy0 : 0 ≤ rho y := hy
      have hyle : rho y ≤ 0 := le_of_not_gt (fun hpos => hnone ⟨y, hpos, hrow⟩)
      exact le_antisymm hyle hy0
    have hmass0 : (∫ x, rho x ∂lebesgue N) = 0 := by
      calc
        _ = ∫ _ : Space N, (0 : ℝ) ∂lebesgue N := integral_congr_ae hzero
        _ = 0 := integral_zero (Space N) ℝ
    rw [hrho.mass] at hmass0
    norm_num at hmass0
  obtain ⟨y, hy, hrow⟩ := hpositive
  have hfar : Integrable (fun x => farLogKernel N (x - y) * rho x) (lebesgue N) := by
    apply (hrow.const_mul (rho y)⁻¹).congr
    apply Eventually.of_forall
    intro x
    change (rho y)⁻¹ * (rho x * farLogKernel N (x - y) * rho y) =
      farLogKernel N (x - y) * rho x
    field_simp [hy.ne'] <;> ring
  have hL1 : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have hmajor : Integrable
      ((fun x => Real.log (3 + ‖y‖) * rho x) +
        (fun x => farLogKernel N (x - y) * rho x)) (lebesgue N) :=
    (hL1.const_mul (Real.log (3 + ‖y‖))).add hfar
  have hweight : Measurable (fun x : Space N => Real.log (2 + ‖x‖)) :=
    (measurable_const.add measurable_norm).log
  have hm : AEStronglyMeasurable (fun x => Real.log (2 + ‖x‖) * rho x) (lebesgue N) :=
    hweight.aestronglyMeasurable.mul hrho.memLp_one.aestronglyMeasurable
  change Integrable (fun x => Real.log (2 + ‖x‖) * rho x) (lebesgue N)
  apply hmajor.mono' hm
  filter_upwards [hrho.nonnegative] with x hx
  have hx0 : 0 ≤ rho x := hx
  have hw : 0 ≤ Real.log (2 + ‖x‖) :=
    Real.log_nonneg (by linarith only [norm_nonneg x])
  change ‖Real.log (2 + ‖x‖) * rho x‖ ≤
    Real.log (3 + ‖y‖) * rho x + farLogKernel N (x - y) * rho x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw hx0)]
  calc
    Real.log (2 + ‖x‖) * rho x ≤
        (Real.log (3 + ‖y‖) + farLogKernel N (x - y)) * rho x :=
      mul_le_mul_of_nonneg_right (log_weight_le_translated_far x y) hx0
    _ = Real.log (3 + ‖y‖) * rho x + farLogKernel N (x - y) * rho x := add_mul _ _ _

end TfcTf000.CriticalLog
