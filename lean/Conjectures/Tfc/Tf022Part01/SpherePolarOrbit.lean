import Conjectures.Tfc.Tf022Part01.SpherePolarization
open TfcTf000 EuclideanGeometry
namespace CriticalScale
theorem kelvin_twice {N : ℕ} (s : ℝ) (c : Space N) {R : ℝ} (hR : 0<R)
    (f : Profile N) {x : Space N} (hx : x≠c) :
    kelvin s c R (kelvin s c R f) x=f x := by
  have hd := dist_pos.mpr hx
  have h : R/(R^2/dist x c)= (R/dist x c)⁻¹ := by field_simp
  simp only [kelvin,dist_inversion_center,inversion_inversion c hR.ne', h,
    Real.inv_rpow (div_nonneg hR.le hd.le),←mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos (div_pos hR hd) s).ne',one_mul]

theorem kelvin_spherePolar {N : ℕ} (s : ℝ) (c : Space N) {R : ℝ} (hR : 0<R)
    (f : Profile N) {x : Space N} (hx : x≠c) :
    kelvin s c R (spherePolar s c R f) x =
    if R≤dist x c then min (f x) (kelvin s c R f x) else max (f x) (kelvin s c R f x) := by
  have hd := dist_pos.mpr hx
  have hk := Real.rpow_nonneg (div_nonneg hR.le hd.le) s
  have hinv := kelvin_twice s c hR f hx
  change (R/dist x c)^s * kelvin s c R f (inversion c R x) = f x at hinv
  change (R/dist x c)^s * spherePolar s c R f (inversion c R x) = _
  rcases lt_trichotomy R (dist x c) with h|h|h
  · have hi : ¬R≤dist (inversion c R x) c := by
      rw [dist_inversion_center,not_le,div_lt_iff₀ hd]; nlinarith [mul_pos hR (sub_pos.mpr h)]
    simp only [spherePolar,ite_eq_right hi,ite_eq_left h.le,mul_min_of_nonneg _ _ hk,hinv]
    exact min_comm _ _
  · have hi : inversion c R x=x := inversion_of_mem_sphere h.symm
    have he : kelvin s c R f x=f x := by simp [kelvin,hi,←h,hR.ne']
    simp [spherePolar,hi,he,←h,hR.ne']
  · have hi : R≤dist (inversion c R x) c := by
      rw [dist_inversion_center,le_div_iff₀ hd]; nlinarith [mul_pos hR (sub_pos.mpr h)]
    simp only [spherePolar,ite_eq_left hi,ite_eq_right (not_le.mpr h),mul_max_of_nonneg _ _ hk,hinv]
    exact max_comm _ _
end CriticalScale
