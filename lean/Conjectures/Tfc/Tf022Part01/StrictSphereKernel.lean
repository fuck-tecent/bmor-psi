import Conjectures.Tfc.Tf022Part01.SphereKernelOrder
open TfcTf000 EuclideanGeometry
namespace CriticalScale
theorem strict_sphere_kernel {N : ℕ} {α R : ℝ} (ha : 0<α) (han : α<N)
    (hR : 0<R) (c x y : Space N) (hx : R<dist x c) (hy : R<dist y c) (hxy : x≠y) :
    (R/dist y c)^((N:ℝ)-α)*rieszKernel N α (x-inversion c R y) <
    rieszKernel N α (x-y) := by
  have hd := sphere_distance_gap c x y hR hx hy
  have H := Real.rpow_lt_rpow_of_neg (dist_pos.mpr hxy) hd (sub_neg.mpr han)
  have hh : (dist y c/R)^(α-(N:ℝ))=(R/dist y c)^((N:ℝ)-α) := by
    rw [show α-(N:ℝ) = -((N:ℝ)-α) by ring,Real.rpow_neg (div_nonneg dist_nonneg hR.le),
      ←Real.inv_rpow (div_nonneg dist_nonneg hR.le),inv_div]
  rw [Real.mul_rpow (div_nonneg dist_nonneg hR.le) dist_nonneg,hh] at H
  simp only [rieszKernel_eq_norm_rpow han,←dist_eq_norm]
  simpa only [mul_left_comm] using mul_lt_mul_of_pos_left H (rieszConstant_pos ha han)
end CriticalScale
