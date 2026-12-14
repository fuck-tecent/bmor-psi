import Conjectures.Tfc.Tf022Part01.InversionMeasure
open TfcTf000 EuclideanGeometry MeasureTheory Set
namespace CriticalScale
theorem exterior_integral {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : 0<R)
    (f : Profile N) (hf : Integrable f volume) :
    let E := {x : Space N | R < dist x c}
    (∫ x, f x) = ∫ x in E, f x + ((R/dist x c)^2)^N*f (inversion c R x) := by
  intro E
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let J := fun x => ((R/dist x c)^2)^N
  let I := inversion c R
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hs : ∀ᵐ x ∂(volume : Measure (Space N)), dist x c ≠ R := by
    apply ae_iff.mpr
    simpa [Metric.sphere] using (Measure.addHaar_sphere_of_ne_zero (volume : Measure (Space N)) c hR.ne')
  have H := inversion_integral hn c hR.ne' (Eᶜ.indicator f)
  have heq : (fun x => J x * Eᶜ.indicator f (I x)) =ᵐ[volume]
      E.indicator (fun x => J x * f (I x)) := by
    filter_upwards [volume.ae_ne c, hs] with x hxc hxr
    have hd := dist_pos.mpr hxc
    have hi : I x ∈ Eᶜ ↔ x ∈ E := by
      change (¬R < dist (inversion c R x) c) ↔ R < dist x c
      rw [dist_inversion_center,not_lt,div_le_iff₀ hd]
      rcases lt_or_gt_of_ne hxr with h|h
      · constructor <;> intro h' <;> nlinarith [mul_pos hR (sub_pos.mpr h)]
      · constructor <;> intro h' <;> nlinarith [mul_pos hR (sub_pos.mpr h)]
    by_cases h : x∈E
    · rw [indicator_of_mem (hi.mpr h),indicator_of_mem h]
    · rw [indicator_of_notMem (fun h' => h (hi.mp h')),indicator_of_notMem h,mul_zero]
  change (∫ x, Eᶜ.indicator f x) = ∫ x, J x*Eᶜ.indicator f (I x) at H
  rw [integral_congr_ae heq,integral_indicator hE,integral_indicator hE.compl] at H
  have hj := (inversion_integrable hn c hR.ne' f).mp hf
  rw [integral_add hf.integrableOn hj.integrableOn,←H,integral_add_compl hE hf]
end CriticalScale
