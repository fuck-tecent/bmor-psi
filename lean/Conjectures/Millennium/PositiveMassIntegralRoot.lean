import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory

theorem Conjectures.Millennium.PositiveMassIntegralRoot : (by
  classical
  exact
    ∀ μ : MeasureTheory.Measure ℝ, ∀ [MeasureTheory.IsFiniteMeasure μ],
      ∀ l u : ℝ, ∀ f : ℝ → ℝ, μ (Set.Icc l u) ≠ 0 →
      ContinuousOn f (Set.Icc l u) → (∫ t in Set.Icc l u, f t ∂μ) = 0 →
      ∃ t ∈ Set.Icc l u, f t = 0) := by
  classical
  intro μ _ l u f hmass hf hzero
  have hμ : μ.restrict (Set.Icc l u) ≠ 0 := by
    intro h
    exact hmass (Measure.restrict_eq_zero.mp h)
  have hint : Integrable f (μ.restrict (Set.Icc l u)) := hf.integrableOn_Icc
  have hnull : (μ.restrict (Set.Icc l u)) (Set.Icc l u)ᶜ = 0 := by simp
  have havg : ⨍ t in Set.Icc l u, f t ∂μ = 0 := by
    rw [average_eq, hzero, smul_zero]
  obtain ⟨x, hx, hfx⟩ := exists_notMem_null_le_average hμ hint hnull
  obtain ⟨y, hy, hfy⟩ := exists_notMem_null_average_le hμ hint hnull
  have hx' : x ∈ Set.Icc l u := by simpa using hx
  have hy' : y ∈ Set.Icc l u := by simpa using hy
  rw [havg] at hfx hfy
  exact isPreconnected_Icc.intermediate_value hx' hy' hf ⟨hfx, hfy⟩
