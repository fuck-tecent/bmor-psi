import Mathlib

theorem Conjectures.TriangleLogSaving.R04b : (∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
 (F : Ω → ℝ) (A v p s₀ M : ℝ),
 (∀ s : ℝ, 0 ≤ s → s ≤ M → μ.real {x | s < F x} ≤ A * Real.exp (-s/v)) →
 (∀ x : Ω, s₀ ≤ F x → p ≤ μ.real {y | F x / 4 ≤ F y}) →
 ∀ x : Ω, s₀ ≤ F x → ∀ s : ℝ, 0 ≤ s → s < F x / 4 → s ≤ M → p ≤ A * Real.exp (-s/v)) := by
  intro Ω _ μ _ F A v p s₀ M htail hmass x hx s hs0 hst hsM
  have hsub : {y : Ω | F x / 4 ≤ F y} ⊆ {y : Ω | s < F y} := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    linarith
  have hmono : μ.real {y : Ω | F x / 4 ≤ F y} ≤ μ.real {y : Ω | s < F y} := by
    apply ENNReal.toReal_mono
    · exact MeasureTheory.measure_ne_top μ _
    · exact MeasureTheory.measure_mono hsub
  exact le_trans (hmass x hx) (le_trans hmono (htail s hs0 hsM))
