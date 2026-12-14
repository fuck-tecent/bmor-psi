import Conjectures.Tfc.Tf022Part01.KelvinCovariance
open TfcTf000 EuclideanGeometry
open scoped InnerProductSpace
namespace CriticalScale
theorem sphere_distance_gap {N : ℕ} (c x y : Space N) {R : ℝ} (hR : 0<R)
    (hx : R < dist x c) (hy : R < dist y c) :
    dist x y < (dist y c/R)*dist x (inversion c R y) := by
  let z := x-c
  let w := y-c
  let t := (R/‖w‖)^2
  have hw : R<‖w‖ := by simpa [w,dist_eq_norm] using hy
  have hz : R<‖z‖ := by simpa [z,dist_eq_norm] using hx
  have hwp := hR.trans hw
  have hI : x-inversion c R y = z-t • w := by
    change x-((R/dist y c)^2 • (y-c)+c) = (x-c)-t • (y-c)
    rw [dist_eq_norm]; dsimp [t,w]; abel
  have hxy : x-y=z-w := by dsimp [z,w]; abel
  have hid : ‖w‖^2*‖x-inversion c R y‖^2-R^2*‖x-y‖^2 =
      (‖w‖^2-R^2)*(‖z‖^2-R^2) := by
    rw [hI,hxy,norm_sub_sq_real z (t • w),norm_sub_sq_real z w,norm_smul,real_inner_smul_right,
      Real.norm_of_nonneg (sq_nonneg (R/‖w‖))]
    dsimp [t]; field_simp [hwp.ne'] <;> ring
  have hgap : 0 < (‖w‖^2-R^2)*(‖z‖^2-R^2) :=
    mul_pos (sub_pos.mpr ((sq_lt_sq₀ hR.le (norm_nonneg w)).2 hw))
      (sub_pos.mpr ((sq_lt_sq₀ hR.le (norm_nonneg z)).2 hz))
  rw [dist_eq_norm,dist_eq_norm y c,dist_eq_norm x (inversion c R y)]
  change ‖x-y‖ < (‖w‖/R)*‖x-inversion c R y‖
  rw [div_mul_eq_mul_div,lt_div_iff₀ hR]
  apply (sq_lt_sq₀ (mul_nonneg (norm_nonneg _) hR.le)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  nlinarith only [hid,hgap]
end CriticalScale
