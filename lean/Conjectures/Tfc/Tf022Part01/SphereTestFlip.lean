import Conjectures.Tfc.Tf022Part01.InversionShape
import Conjectures.Tfc.Tf022Part01.ConformalMoment
open TfcTf000 EuclideanGeometry
open scoped InnerProductSpace
namespace CriticalScale
theorem sphere_test_flip {N : ℕ} {R : ℝ} (hR : 0<R) (c y : Space N) (hy : y≠c) :
    sphereTest R c (inversion c (orthogonalRadius R c) y) = -sphereTest R c y := by
  let S := orthogonalRadius R c
  let z := y-c
  let a := (S/dist y c)^2
  have hs : S^2=R^2+‖c‖^2 := Real.sq_sqrt (by positivity)
  have hz : 0<‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hsp : 0<S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  have ha : 0<a := sq_pos_of_pos (div_pos hsp (dist_pos.mpr hy))
  have haz : a*‖z‖^2=R^2+‖c‖^2 := by
    dsimp [a,z]; rw [dist_eq_norm,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hz.ne'),hs]
  have he : inversion c S y = a • z+c := rfl
  have hb : ‖inversion c S y-c‖^2=a^2*‖z‖^2 := by rw [he,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg ha.le,mul_pow]
  have hden : ‖inversion c S y‖^2+R^2=a*(‖y‖^2+R^2) := by
    have hy' : y=z+c := (sub_add_cancel y c).symm
    rw [he,norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_of_nonneg ha.le,mul_pow]
    rw [hy']
    rw [norm_add_sq_real]
    linear_combination (a-1)*haz
  change (‖inversion c S y-c‖^2-(R^2+‖c‖^2))/(‖inversion c S y‖^2+R^2) =
    -((‖z‖^2-(R^2+‖c‖^2))/(‖y‖^2+R^2))
  rw [hb,hden]
  have hd := add_pos_of_nonneg_of_pos (sq_nonneg ‖y‖) (sq_pos_of_pos hR)
  field_simp [ha.ne',hd.ne']
  linear_combination (a+1)*haz
end CriticalScale
