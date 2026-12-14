import Conjectures.Tfc.Tf022Part01.InversionJacobian
open EuclideanGeometry TfcTf000 MeasureTheory Set
namespace CriticalScale
theorem inversion_integrable {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : R≠0) (g : Profile N) :
    Integrable g volume ↔ Integrable (fun y => ((R/dist y c)^2)^N*g (inversion c R y)) volume := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let S : Set (Space N) := {c}ᶜ
  have hImg : inversion c R '' S=S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact fun h => hy ((inversion_eq_center hR).mp h)
    · intro hx
      exact ⟨inversion c R x,fun h => hx ((inversion_eq_center hR).mp h),inversion_inversion c hR x⟩
  have H := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure (Space N)) (f:=inversion c R)
    (f':=fun x => fderiv ℝ (inversion c R) x) (show MeasurableSet S from (measurableSet_singleton c).compl)
    (fun x hx => (hasFDerivAt_inversion (R:=R) (show x≠c from hx)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (inversion_injective c hR).injOn g
  simpa only [IntegrableOn,hImg,S,restrict_compl_singleton,inversion_det,smul_eq_mul] using H
end CriticalScale
