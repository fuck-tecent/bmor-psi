import Conjectures.Tfc.Tf022Part01.InversionJacobian
import Conjectures.Tfc.Tf022Part01.RieszLimitRows
open TfcTf000 MeasureTheory EuclideanGeometry Filter SmallSetInteraction
namespace CriticalScale
noncomputable def kelvin {N : ℕ} (s : ℝ) (c : Space N) (R : ℝ) (f : Profile N) (x : Space N) :=
  (R/dist x c)^s*f (inversion c R x)
theorem inversion_kernel {N : ℕ} {α R : ℝ} (han : α<N) (hR : 0<R) {c x y : Space N} (hx : x≠c) (hy : y≠c) :
    rieszKernel N α (inversion c R x-inversion c R y)=
    (R/dist x c)^(α-(N:ℝ))*(R/dist y c)^(α-(N:ℝ))*rieszKernel N α (x-y) := by
  have hdist := dist_inversion_inversion hx hy R
  have hfac : R^2/(dist x c*dist y c)=(R/dist x c)*(R/dist y c) := by ring
  rw [hfac] at hdist
  have h₁ := div_pos hR (dist_pos.mpr hx)
  have h₂ := div_pos hR (dist_pos.mpr hy)
  simp only [rieszKernel_eq_norm_rpow han,←dist_eq_norm,hdist,Real.mul_rpow (mul_nonneg h₁.le h₂.le) dist_nonneg,
    Real.mul_rpow h₁.le h₂.le]
  ring
theorem kelvin_potential {N : ℕ} (hn : 1≤N) {α R : ℝ} (han : α<N) (hR : 0<R)
    (c : Space N) (f : Profile N) {x : Space N} (hx : x≠c) :
    kelvin ((N:ℝ)-α) c R (densityPotential N α f) x=densityPotential N α (kelvin ((N:ℝ)+α) c R f) x := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  unfold kelvin densityPotential lebesgue
  rw [inversion_integral hn c hR.ne' (fun y => rieszKernel N α (inversion c R x-y)*f y),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne c] with y hy
  have hx' := div_pos hR (dist_pos.mpr hx)
  have hy' := div_pos hR (dist_pos.mpr hy)
  rw [inversion_kernel han hR hx hy]
  have hcan : (R/dist x c)^((N:ℝ)-α)*(R/dist x c)^(α-(N:ℝ))=1 := by
    rw [←Real.rpow_add hx',show (N:ℝ)-α+(α-(N:ℝ))=0 by ring,Real.rpow_zero]
  have hj : ((R/dist y c)^2)^N*(R/dist y c)^(α-(N:ℝ))=(R/dist y c)^((N:ℝ)+α) := by
    rw [←Real.rpow_natCast ((R/dist y c)^2) N,←Real.rpow_two,←Real.rpow_mul hy'.le,←Real.rpow_add hy']
    congr 1; ring
  linear_combination (rieszKernel N α (x-y)*f (inversion c R y))*
    ((((R/dist y c)^2)^N*(R/dist y c)^(α-(N:ℝ)))*hcan+hj)
end CriticalScale
