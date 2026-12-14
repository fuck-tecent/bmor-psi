import Conjectures.Tfc.Tf028.CriticalLogLogMoment
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual logarithmic far rows and continuity before any density height bound

F045 / TF028, original Section 4. The literal far kernel is a continuous
logarithm of max(1,norm). Its true translated log-weight bound and the
actual L1/log-moment inputs give all rows and the local dominated-integral
continuity. Signed densities are allowed in this supporting interface.
Every original full-class maximizer supplies these inputs without height,
compact support, L2 or a selected-branch premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

def farLogPotential {N : ℕ} (rho : Profile N) : Profile N :=
  fun x => ∫ y, farLogKernel N (x - y) * rho y ∂lebesgue N

theorem farLogKernel_eq_log_max {N : ℕ} (z : Space N) :
    farLogKernel N z = Real.log (max 1 ‖z‖) := by
  by_cases hz : ‖z‖ < 1
  · have hball : z ∈ Metric.ball (0 : Space N) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hnot : z ∉ (Metric.ball (0 : Space N) 1)ᶜ := fun h => h hball
    rw [farLogKernel, indicator_of_notMem hnot, max_eq_left hz.le, Real.log_one]
  · have hfar : z ∈ (Metric.ball (0 : Space N) 1)ᶜ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right] using hz
    rw [farLogKernel, indicator_of_mem hfar, max_eq_right (le_of_not_gt hz)]

theorem farLogKernel_continuous (N : ℕ) : Continuous (farLogKernel N) := by
  have hc : Continuous (fun z : Space N => Real.log (max 1 ‖z‖)) :=
    (continuous_const.max continuous_norm).log (fun z =>
      (zero_lt_one.trans_le (le_max_left (1 : ℝ) ‖z‖)).ne')
  exact hc.congr (fun z => (farLogKernel_eq_log_max z).symm)

/-- Actual global far-row log-weight domination, including the totalized
zero distance and the unit-distance seam. -/
theorem farLogKernel_sub_le_log_weights {N : ℕ} (x y : Space N) :
    farLogKernel N (x - y) ≤ Real.log (2 + ‖x‖) + Real.log (2 + ‖y‖) := by
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hxy : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg hx hy
  have h1 : 1 ≤ (2 + ‖x‖) * (2 + ‖y‖) := by nlinarith only [hx, hy, hxy]
  have hsum : ‖x‖ + ‖y‖ ≤ (2 + ‖x‖) * (2 + ‖y‖) := by
    nlinarith only [hx, hy, hxy]
  have hmax : max 1 ‖x - y‖ ≤ (2 + ‖x‖) * (2 + ‖y‖) :=
    max_le h1 ((norm_sub_le x y).trans hsum)
  rw [farLogKernel_eq_log_max]
  calc
    Real.log (max 1 ‖x - y‖) ≤ Real.log ((2 + ‖x‖) * (2 + ‖y‖)) :=
      Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hmax
    _ = Real.log (2 + ‖x‖) + Real.log (2 + ‖y‖) :=
      Real.log_mul (by positivity) (by positivity)

private theorem log_weight_norm_integrable {N : ℕ} {rho : Profile N}
    (hlog : FiniteLogMoment rho) :
    Integrable (fun y => Real.log (2 + ‖y‖) * ‖rho y‖) (lebesgue N) := by
  apply hlog.norm.congr
  apply Eventually.of_forall
  intro y
  have hw : 0 ≤ Real.log (2 + ‖y‖) := Real.log_nonneg (by linarith only [norm_nonneg y])
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw]

private theorem far_row_norm_le {N : ℕ} (rho : Profile N) (x y : Space N) :
    ‖farLogKernel N (x - y) * rho y‖ ≤
      Real.log (2 + ‖x‖) * ‖rho y‖ + Real.log (2 + ‖y‖) * ‖rho y‖ := by
  calc
    _ = farLogKernel N (x - y) * ‖rho y‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (farLogKernel_nonneg N _)]
    _ ≤ (Real.log (2 + ‖x‖) + Real.log (2 + ‖y‖)) * ‖rho y‖ :=
      mul_le_mul_of_nonneg_right (farLogKernel_sub_le_log_weights x y) (norm_nonneg _)
    _ = _ := add_mul _ _ _

private theorem far_row_measurable {N : ℕ} {rho : Profile N}
    (hrho : AEStronglyMeasurable rho (lebesgue N)) (x : Space N) :
    AEStronglyMeasurable (fun y => farLogKernel N (x - y) * rho y) (lebesgue N) :=
  ((farLogKernel_continuous N).measurable.comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hrho

/-- All actual far rows are finite, with no boundedness or support premise. -/
theorem farLogPotential_rows {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) (hlog : FiniteLogMoment rho) :
    ∀ x : Space N, Integrable (fun y => farLogKernel N (x - y) * rho y) (lebesgue N) := by
  intro x
  have hmajor : Integrable (fun y => Real.log (2 + ‖x‖) * ‖rho y‖ +
      Real.log (2 + ‖y‖) * ‖rho y‖) (lebesgue N) :=
    (h1.norm.const_mul (Real.log (2 + ‖x‖))).add (log_weight_norm_integrable hlog)
  apply hmajor.mono' (far_row_measurable h1.aestronglyMeasurable x)
  exact Eventually.of_forall (far_row_norm_le rho x)

/-- The genuine logarithmic moment supplies a local majorant; actual
continuity is obtained before a height bound or compact support of rho. -/
theorem farLogPotential_continuous {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) (hlog : FiniteLogMoment rho) :
    Continuous (farLogPotential rho) := by
  apply continuous_iff_continuousAt.mpr
  intro x0
  have hmajor : Integrable (fun y => Real.log (3 + ‖x0‖) * ‖rho y‖ +
      Real.log (2 + ‖y‖) * ‖rho y‖) (lebesgue N) :=
    (h1.norm.const_mul (Real.log (3 + ‖x0‖))).add (log_weight_norm_integrable hlog)
  have hneighborhood : ∀ᶠ x in 𝓝 x0, ‖x‖ ≤ ‖x0‖ + 1 := by
    filter_upwards [Metric.ball_mem_nhds x0 (show (0 : ℝ) < 1 from zero_lt_one)] with x hx
    have hx1 : ‖x - x0‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have htriangle : ‖x‖ ≤ ‖x - x0‖ + ‖x0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - x0) x0
    linarith only [hx1, htriangle]
  apply continuousAt_of_dominated
    (Eventually.of_forall (far_row_measurable h1.aestronglyMeasurable)) ?_ hmajor ?_
  · filter_upwards [hneighborhood] with x hx
    apply Eventually.of_forall
    intro y
    have hlogx : Real.log (2 + ‖x‖) ≤ Real.log (3 + ‖x0‖) :=
      Real.log_le_log (by positivity) (by linarith only [hx])
    exact (far_row_norm_le rho x y).trans
      (add_le_add (mul_le_mul_of_nonneg_right hlogx (norm_nonneg (rho y))) le_rfl)
  · apply Eventually.of_forall
    intro y
    exact (((farLogKernel_continuous N).comp
      (continuous_id.sub continuous_const)).mul_const (rho y)).continuousAt

end TfcTf000.CriticalLog
