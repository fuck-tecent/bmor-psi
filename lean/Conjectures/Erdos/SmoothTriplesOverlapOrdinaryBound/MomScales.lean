import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic

namespace OrdinaryPairInput
open Filter Topology

open Real

theorem cube_scale {X : ℝ} (hx : 64 ≤ log X) :
    let U := (log X) ^ (1/3:ℝ)
    4 ≤ U ∧ U^3 = log X ∧ 4*U ≤ log X := by
  intro U
  have h : 0 ≤ log X := by linarith
  have hu : 0 ≤ U := by unfold U; positivity
  have eq : U^3 = log X := by
    unfold U
    rw [← Real.rpow_mul_natCast h]
    norm_num
  have lo : 4 ≤ U := by
    by_contra! he
    have := pow_lt_pow_left₀ he hu (by decide : (3:ℕ) ≠ 0)
    linarith
  refine ⟨lo,eq,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ U^2 by nlinarith) hu]

theorem scale_point {X Y U : ℝ} (hx : 1 < X) (hu : 4 ≤ U) (hu' : 4*U ≤ log X)
    (hy : 0 < Y) (hl : |log (Y/X)| ≤ 2*U) :
    1 ≤ Y ∧ Y ≤ X^2 ∧ log X ≤ 2*log Y := by
  rw [log_div hy.ne' (by linarith : X ≠ 0), abs_le] at hl
  refine ⟨(Real.log_nonneg_iff hy).mp (by linarith), ?_, by linarith⟩
  apply (Real.log_le_log_iff hy (by positivity : 0 < X^2)).mp
  rw [Real.log_pow]
  norm_num
  linarith

theorem scale_q {X U : ℝ} (hx : 64 ≤ log X) (hu : 4 ≤ U) (he : U^3 = log X)
    (q : ℕ) (hq : 0 < q) (hq' : (q:ℝ) ≤ (log X)^(1/1000:ℝ)) :
    (q:ℝ) ≤ U ∧ log (q:ℝ) ≤ √(log X) := by
  have hqU : (q:ℝ) ≤ U := by
    have h := hq'.trans (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ log X by linarith)
      (by norm_num : (1/1000:ℝ) ≤ 1/3))
    rw [← he, ← Real.rpow_natCast_mul (by linarith : 0 ≤ U)] at h
    norm_num at h
    exact h
  refine ⟨hqU, le_trans (Real.log_le_sub_one_of_pos (by positivity : 0 < (q:ℝ))) ?_⟩
  have h := Real.le_sqrt_of_sq_le (show U^2 ≤ log X by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ U by linarith) (sq_nonneg U)])
  linarith

end OrdinaryPairInput
