import Conjectures.Tfc.Tf022Part01.StrictSphereKernel
open TfcTf000 EuclideanGeometry
namespace CriticalScale
theorem cross_kernel_symm {N : ℕ} {α R : ℝ} (han : α<N) (hR : 0<R) (c x y : Space N)
    (hx : x≠c) (hy : y≠c) :
    (R/dist x c)^((N:ℝ)-α)*rieszKernel N α (inversion c R x-y) =
    (R/dist y c)^((N:ℝ)-α)*rieszKernel N α (x-inversion c R y) := by
  have hx0 := div_pos hR (dist_pos.mpr hx)
  have hy0 := div_pos hR (dist_pos.mpr hy)
  have hiy : inversion c R y≠c := fun h => hy ((inversion_eq_center hR.ne').mp h)
  have H := inversion_kernel han hR hx hiy
  rw [inversion_inversion c hR.ne',dist_inversion_center] at H
  have he : R/(R^2/dist y c)=(R/dist y c)⁻¹ := by field_simp
  have hc : (R/dist x c)^((N:ℝ)-α)*(R/dist x c)^(α-(N:ℝ))=1 := by
    rw [←Real.rpow_add hx0,show (N:ℝ)-α+(α-(N:ℝ))=0 by ring,Real.rpow_zero]
  have hd : ((R/dist y c)⁻¹)^(α-(N:ℝ))=(R/dist y c)^((N:ℝ)-α) := by
    rw [Real.inv_rpow hy0.le,←Real.rpow_neg hy0.le,neg_sub]
  rw [H,he,hd,←mul_assoc,←mul_assoc,hc,one_mul]
end CriticalScale
