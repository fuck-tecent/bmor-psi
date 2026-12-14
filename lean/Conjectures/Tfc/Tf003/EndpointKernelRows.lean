import Conjectures.Tfc.Tf003.EndpointKernel

-- Adapted from the original TFC 4.32.1 reference, published in the Goldbach Proofs
-- Apache-2.0 repository (commit 243c7a8980cd5688cb28803d8a461ec88d290945).
-- This port updates the package namespace and checker to 4.36.0.

/-!
# Actual kernel rows and uniform lower denominator near alpha=N

Same F034 source E3/E4. This consumes the proved signed-deviation estimate;
neither original-equation normalization nor a profile bound is assumed here.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TfcTf000.EndpointKernel

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

theorem row_integrable_and_error {N : ℕ} (hN : 1 ≤ N) {d delta t z : ℝ}
    (hd : 0 < d) (hdelta : 0 ≤ delta) (hdd : delta ≤ d)
    (ht : 1 < t) (hz : 1 < z) (hconj : 1 / t + 1 / z = 1)
    (hdt : d * t < (N : ℝ)) {rho : Profile N}
    (hrho : MemLp rho (ENNReal.ofReal z) (lebesgue N))
    (hL1 : Integrable rho (lebesgue N))
    (hsupp : ∀ᵐ y ∂lebesgue N, y ∉ Metric.ball (0 : Space N) 1 → rho y = 0)
    {x : Space N} (hx : x ∈ Metric.closedBall (0 : Space N) 1) :
    Integrable (fun y => ‖x - y‖ ^ (-delta) * rho y) (lebesgue N) ∧
    |(∫ y, ‖x - y‖ ^ (-delta) * rho y ∂lebesgue N) -
        (∫ y, rho y ∂lebesgue N)| ≤
      deviationConstant N d t * delta *
        (∫ y, ‖rho y‖ ^ z ∂lebesgue N) ^ (1 / z) := by
  obtain ⟨hE, hb⟩ := signed_deviation_bound hN hd hdelta hdd ht hz hconj hdt hrho hsupp hx
  have hK : Integrable (fun y => ‖x - y‖ ^ (-delta) * rho y) (lebesgue N) := by
    apply (hE.add hL1).congr
    filter_upwards [] with y
    change (‖x - y‖ ^ (-delta) - 1) * rho y + rho y =
      ‖x - y‖ ^ (-delta) * rho y
    ring
  refine ⟨hK, ?_⟩
  have heq : (fun y => (‖x - y‖ ^ (-delta) - 1) * rho y) =
      fun y => ‖x - y‖ ^ (-delta) * rho y - rho y := by funext y; ring
  rw [heq, integral_sub hK hL1] at hb
  exact hb

theorem kernel_lower_ae {N : ℕ} (hN : 1 ≤ N) {d delta : ℝ}
    (hdelta : 0 ≤ delta) (hdd : delta ≤ d)
    {x : Space N} (hx : x ∈ Metric.closedBall (0 : Space N) 1) :
    ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball (0 : Space N) 1 →
      (2 : ℝ) ^ (-d) ≤ ‖x - y‖ ^ (-delta) := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ y ∂lebesgue N, y ≠ x := ae_iff.mpr (by simp [lebesgue])
  filter_upwards [hne] with y hy hB
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
  have hdist : ‖x - y‖ ≤ 2 := by
    have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hy' : ‖y‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hB
    have h := norm_sub_le x y
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith : -d ≤ -delta)).trans
      (Real.rpow_le_rpow_of_nonpos hxy hdist (by linarith))

/-- An actual integral lower bound, valid for every nonnegative density with
the stated finite row. This remains true for boundary observation points. -/
theorem row_lower {N : ℕ} (hN : 1 ≤ N) {d delta : ℝ}
    (hdelta : 0 ≤ delta) (hdd : delta ≤ d) {rho : Profile N}
    (hL1 : Integrable rho (lebesgue N))
    (hrho : ∀ᵐ y ∂lebesgue N, 0 ≤ rho y)
    (hsupp : ∀ᵐ y ∂lebesgue N, y ∉ Metric.ball (0 : Space N) 1 → rho y = 0)
    {x : Space N} (hx : x ∈ Metric.closedBall (0 : Space N) 1)
    (hK : Integrable (fun y => ‖x - y‖ ^ (-delta) * rho y) (lebesgue N)) :
    (2 : ℝ) ^ (-d) * (∫ y, rho y ∂lebesgue N) ≤
      ∫ y, ‖x - y‖ ^ (-delta) * rho y ∂lebesgue N := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hL1.const_mul _) hK
  filter_upwards [kernel_lower_ae hN hdelta hdd hx, hrho, hsupp] with y hk hp hs
  by_cases hy : y ∈ Metric.ball (0 : Space N) 1
  · exact mul_le_mul_of_nonneg_right (hk hy) hp
  · simp [hs hy]

end TfcTf000.EndpointKernel
