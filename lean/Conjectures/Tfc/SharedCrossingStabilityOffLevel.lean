import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

theorem Conjectures.Tfc.SharedCrossingStabilityOffLevel : (by
  classical
  exact ∀ {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (h m : X → ℝ) (c δ : ℝ), 0 < δ → Measurable m →
    MeasureTheory.Integrable h μ → MeasureTheory.Integrable (fun x => m x*h x) μ →
    (∀ᵐ x ∂μ, 0 ≤ (m x-c)*h x) →
    δ*(∫ x in {x | δ ≤ |m x-c|}, |h x| ∂μ) ≤
      |(∫ x, m x*h x ∂μ) - c*(∫ x, h x ∂μ)|) := by
  intro X _ μ h m c δ hδ hm ih imh hnn
  let S : Set X := {x | δ ≤ |m x - c|}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hm.sub measurable_const))
  let g : X → ℝ := fun x => (m x - c) * h x
  have ig : MeasureTheory.Integrable g μ := by
    have h1 : MeasureTheory.Integrable (fun x => m x * h x - c * h x) μ :=
      imh.sub (ih.const_mul c)
    exact h1.congr (Filter.Eventually.of_forall fun x => by dsimp [g]; ring)
  have hle_ae : (fun x => δ * |h x|) ≤ᵐ[μ.restrict S] g := by
    filter_upwards [MeasureTheory.ae_restrict_mem hS,
      MeasureTheory.ae_restrict_of_ae hnn] with x hxS hxnn
    change δ * |h x| ≤ (m x - c) * h x
    have habs : |(m x - c) * h x| = (m x - c) * h x := abs_of_nonneg hxnn
    rw [← habs, abs_mul]
    exact mul_le_mul_of_nonneg_right hxS (abs_nonneg (h x))
  have h1 : δ * ∫ x in S, |h x| ∂μ = ∫ x in S, δ * |h x| ∂μ :=
    (MeasureTheory.integral_const_mul δ (fun x => |h x|)).symm
  have h2 : ∫ x in S, δ * |h x| ∂μ ≤ ∫ x in S, g x ∂μ :=
    MeasureTheory.integral_mono_ae ((ih.abs.const_mul δ).integrableOn) ig.integrableOn hle_ae
  have h3 : ∫ x in S, g x ∂μ ≤ ∫ x, g x ∂μ :=
    MeasureTheory.setIntegral_le_integral ig hnn
  have h4 : ∫ x, g x ∂μ = (∫ x, m x * h x ∂μ) - c * (∫ x, h x ∂μ) := by
    have heq : g = fun x => m x * h x - c * h x := by ext x; dsimp [g]; ring
    rw [heq, MeasureTheory.integral_sub imh (ih.const_mul c), MeasureTheory.integral_const_mul]
  calc
    δ * ∫ x in S, |h x| ∂μ = ∫ x in S, δ * |h x| ∂μ := h1
    _ ≤ ∫ x in S, g x ∂μ := h2
    _ ≤ ∫ x, g x ∂μ := h3
    _ = (∫ x, m x * h x ∂μ) - c * (∫ x, h x ∂μ) := h4
    _ ≤ |(∫ x, m x * h x ∂μ) - c * (∫ x, h x ∂μ)| := le_abs_self _
