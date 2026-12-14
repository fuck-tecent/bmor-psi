import Conjectures.Tfc.Tf022Part01.InversionMeasure
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale
theorem inversion_mass_transfer {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : 0<R)
    (F G : Profile N) (hF : Integrable F volume) (hm : Measurable G) (hg : ∀ x, 0≤G x)
    (he : (fun x => G x + ((R/dist x c)^2)^N * G (inversion c R x)) =ᵐ[volume]
      fun x => F x + ((R/dist x c)^2)^N * F (inversion c R x)) :
    (∫ x, G x) = ∫ x, F x := by
  let A (f : Profile N) (x : Space N) := ((R/dist x c)^2)^N * f (inversion c R x)
  have hi (f : Profile N) : Integrable f volume → Integrable (A f) volume :=
    (inversion_integrable hn c hR.ne' f).mp
  have hs : Integrable (fun x => G x + A G x) volume := (hF.add (hi F hF)).congr he.symm
  have hG : Integrable G volume := by
    apply hs.mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (hg x)]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (sq_nonneg _) _) (hg _))
  have h := integral_congr_ae he
  change (∫ x, G x + A G x) = ∫ x, F x + A F x at h
  rw [integral_add hG (hi G hG),integral_add hF (hi F hF)] at h
  have eqA (f : Profile N) : (∫ x, A f x) = ∫ x, f x := (inversion_integral hn c hR.ne' f).symm
  rw [eqA,eqA] at h
  linarith
end CriticalScale
