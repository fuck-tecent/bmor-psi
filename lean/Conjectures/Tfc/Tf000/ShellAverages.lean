import Conjectures.Tfc.Tf000.Definitions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.



noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.ShellAverages

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

def innerStrip (N : ℕ) (R delta : ℝ) : Set (Space N) :=
  {x | R - delta < ‖x‖ ∧ ‖x‖ < R}

theorem innerStrip_eq_sdiff (N : ℕ) (R delta : ℝ) :
    innerStrip N R delta =
      Metric.ball (0 : Space N) R \ Metric.closedBall 0 (R - delta) := by
  ext x
  simp only [innerStrip, mem_setOf_eq, mem_diff, Metric.mem_ball,
    Metric.mem_closedBall, dist_zero_right, not_le]
  exact and_comm

theorem innerStrip_volume_finite (N : ℕ) (R delta : ℝ) :
    lebesgue N (innerStrip N R delta) < ∞ := by
  rw [innerStrip_eq_sdiff]
  exact lt_of_le_of_lt (measure_mono diff_subset) measure_ball_lt_top

private theorem ball_real (N : ℕ) {r : ℝ} (hr : 0 < r) :
    (lebesgue N).real (Metric.ball (0 : Space N) r) =
      r ^ N * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hr
  change (lebesgue N (Metric.ball 0 r)).toReal =
    r ^ N * (lebesgue N (Metric.ball 0 1)).toReal
  simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using congrArg ENNReal.toReal h

private theorem unitBall_real_pos (N : ℕ) :
    0 < (lebesgue N).real (Metric.ball (0 : Space N) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem innerStrip_real_eq {N : ℕ} {R delta : ℝ} (hR : 0 < R)
    (hdelta : 0 < delta) (hdeltaR : delta < R) :
    (lebesgue N).real (innerStrip N R delta) =
      (R ^ N - (R - delta) ^ N) * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  rw [innerStrip_eq_sdiff,
    measureReal_sdiff (Metric.closedBall_subset_ball (by linarith))
      measurableSet_closedBall measure_ball_lt_top.ne,
    ball_real N hR, Measure.addHaar_real_closedBall (lebesgue N) 0 (by linarith)]
  simp only [finrank_euclideanSpace_fin]
  ring

theorem innerStrip_real_pos {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ} (hR : 0 < R)
    (hdelta : 0 < delta) (hdeltaR : delta < R) :
    0 < (lebesgue N).real (innerStrip N R delta) := by
  rw [innerStrip_real_eq hR hdelta hdeltaR]
  exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by linarith)
    (by omega : N ≠ 0))) (unitBall_real_pos N)

theorem innerStrip_volume_pos {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ} (hR : 0 < R)
    (hdelta : 0 < delta) (hdeltaR : delta < R) : 0 < lebesgue N (innerStrip N R delta) := by
  exact ((measureReal_ne_zero_iff (innerStrip_volume_finite N R delta).ne).mp
    (innerStrip_real_pos hN hR hdelta hdeltaR).ne').bot_lt

theorem exists_mem_innerStrip_of_ae {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hdelta : 0 < delta) (hdeltaR : delta < R) {P : Space N → Prop}
    (hP : ∀ᵐ x ∂lebesgue N, P x) : ∃ x, x ∈ innerStrip N R delta ∧ P x :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (innerStrip_volume_pos hN hR hdelta hdeltaR).ne' (ae_restrict_of_ae hP)

end TfcTf000.ShellAverages
