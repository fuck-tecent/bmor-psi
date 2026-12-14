import Conjectures.Tfc.Tf000.Definitions
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
open TfcTf000 EuclideanGeometry MeasureTheory Set
namespace CriticalScale
theorem inversion_det {N : ℕ} (c x : Space N) (R : ℝ) :
    |(fderiv ℝ (inversion c R) x).det|=((R/dist x c)^2)^N := by
  rw [fderiv_inversion]
  let K := (ℝ ∙ (x-c))ᗮ
  change |LinearMap.det (((R/dist x c)^2) • K.reflection.toLinearMap)|=_
  rw [LinearMap.det_smul,K.det_reflection,abs_mul]
  simp [Space,abs_pow,sq_abs]
theorem inversion_integral {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : R≠0) (g : Profile N) :
    (∫ y, g y) = ∫ y, ((R/dist y c)^2)^N*g (inversion c R y) := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let S : Set (Space N) := {c}ᶜ
  have hImg : inversion c R '' S=S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact fun h => hy ((inversion_eq_center hR).mp h)
    · intro hx
      exact ⟨inversion c R x,fun h => hx ((inversion_eq_center hR).mp h),inversion_inversion c hR x⟩
  have H := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Space N)) (f:=inversion c R)
    (f':=fun x => fderiv ℝ (inversion c R) x) (show MeasurableSet S from (measurableSet_singleton c).compl)
    (fun x hx => (hasFDerivAt_inversion (R:=R) (show x≠c from hx)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (inversion_injective c hR).injOn g
  simpa only [hImg,S,restrict_compl_singleton,inversion_det,smul_eq_mul] using H
end CriticalScale
