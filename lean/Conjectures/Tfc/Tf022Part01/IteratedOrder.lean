import Conjectures.Tfc.Tf022Part01.SphereExteriorIntegral
open MeasureTheory
namespace CriticalScale

theorem iterated_order {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B : X → X → ℝ) (g : X → ℝ)
    (hA : ∀ᵐ x ∂μ, Integrable (A x) μ) (hB : ∀ᵐ x ∂μ, Integrable (B x) μ)
    (ha : Integrable (fun x => ∫ y, A x y ∂μ) μ) (hb : Integrable (fun x => ∫ y, B x y ∂μ) μ)
    (hgain : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, A x y ≤ B x y ∧ (B x y = A x y → 0≤g x*g y))
    (he : (∫ x, ∫ y, B x y ∂μ ∂μ) ≤ ∫ x, ∫ y, A x y ∂μ ∂μ) :
    (∀ᵐ x ∂μ, 0≤g x) ∨ (∀ᵐ x ∂μ, g x≤0) := by
  have hr : ∀ᵐ x ∂μ, (∫ y, A x y ∂μ) ≤ ∫ y, B x y ∂μ := by
    filter_upwards [hA,hB,hgain] with x h₁ h₂ h₃
    exact integral_mono_ae h₁ h₂ (h₃.mono fun _ h => h.1)
  have hdiff : (∫ x, ((∫ y, B x y ∂μ) - ∫ y, A x y ∂μ) ∂μ) = 0 := by
    rw [integral_sub hb ha,sub_eq_zero]
    exact le_antisymm he (integral_mono_ae ha hb hr)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hr.mono fun _ h => sub_nonneg.mpr h) (hb.sub ha)).mp hdiff
  have hpair : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0≤g x*g y := by
    filter_upwards [hA,hB,hgain,hz] with x h₁ h₂ h₃ hx
    have hzero : (∫ y, B x y - A x y ∂μ)=0 := by rw [integral_sub h₂ h₁]; exact hx
    have hp := (integral_eq_zero_iff_of_nonneg_ae (h₃.mono fun _ h => sub_nonneg.mpr h.1) (h₂.sub h₁)).mp hzero
    filter_upwards [hp,h₃] with y hy h
    exact h.2 (sub_eq_zero.mp hy)
  by_cases h : ∀ᵐ x ∂μ, 0≤g x
  · exact Or.inl h
  right
  by_contra hh
  apply h
  filter_upwards [hpair] with x hx
  by_contra! hxneg
  apply hh
  filter_upwards [hx] with y hy
  by_contra! hypos
  exact (mul_neg_of_neg_of_pos hxneg hypos).not_ge hy
end CriticalScale
