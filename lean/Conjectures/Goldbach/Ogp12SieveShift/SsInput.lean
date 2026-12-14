import Conjectures.Goldbach.Ogp12SieveShift.SsBasis
import Conjectures.Goldbach.Ogp12FiPrimes.Assembly

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Ogp12FiPrimes_aux Ogp12FiWeighted_aux Filter Topology
noncomputable section

set_option maxHeartbeats 700000 in
lemma ssVolume {x : ℝ} (hx : 4 ≤ x) :
    Real.pi / 2 * x - 4 * Real.sqrt x ≤ primeIntegral x * (Real.log x)^2 := by
  have hx0 : 0 ≤ x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hR : 2 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0).mpr (by linarith)
  have ha : Continuous (arcHeight x) := by unfold arcHeight; fun_prop
  have hb : ContinuousOn (fun u : ℝ => arcHeight x u / Real.log u) (Set.Icc 2 (Real.sqrt x)) := by
    intro u hu
    have hu' : 1 < u := by linarith [hu.1]
    exact ((ha.continuousAt).div (Real.continuousAt_log (by linarith))
      (Real.log_pos hu').ne').continuousWithinAt
  have h1 : (∫ u in (0:ℝ)..2, arcHeight x u) ≤ 2 * Real.sqrt x := by
    refine le_trans (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
      (ha.intervalIntegrable 0 2) (intervalIntegrable_const (c := Real.sqrt x))
      (fun u _ => (arcHeight_bounds x u).2)) ?_
    simp [intervalIntegral.integral_const]
  have h2 : (∫ u in (2:ℝ)..Real.sqrt x, arcHeight x u) ≤
      Real.log x / 2 * ∫ u in (2:ℝ)..Real.sqrt x, arcHeight x u / Real.log u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hR (ha.intervalIntegrable _ _)
      (((hb.mono (by rw [Set.uIcc_of_le hR])).intervalIntegrable).const_mul _) ?_
    intro u hu
    have hu' : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    have ht := Real.log_le_log (show 0 < u by linarith [hu.1]) hu.2
    rw [Real.log_sqrt hx0] at ht
    rw [← mul_div_assoc, le_div_iff₀ hu', mul_comm (arcHeight x u)]
    exact mul_le_mul_of_nonneg_right ht (arcHeight_bounds x u).1
  have h3 := arcHeight_integral hx0
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ha.intervalIntegrable 0 2) (ha.intervalIntegrable 2 (Real.sqrt x))] at h3
  have h4 : unweightedIntegral x / Real.log x ≤ 2 * primeIntegral x := by
    rw [two_mul_primeIntegral_eq hx]
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by linarith) ?_)
    intro u hu
    exact div_nonneg (unweightedIntegral_nonneg _) (mul_nonneg (by linarith [hu.1]) (sq_nonneg _))
  rw [div_le_iff₀ hl, unweightedIntegral_eq_intervalIntegral hx] at h4
  linarith only [h1, h2, h3, mul_le_mul_of_nonneg_right h4 hl.le]

lemma ssBV : SsBV := by
  intro θ hθ hθ'
  obtain ⟨K,X₀,hK,h⟩ := prime_weighted hθ hθ' 4 1
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop X₀)] with X hx
  intro a
  have ht := h X hx a (fun _ => X) (fun _ _ => ⟨by positivity,le_rfl⟩)
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] at ht
  simp only [Real.rpow_one] at ht
  exact ht

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
