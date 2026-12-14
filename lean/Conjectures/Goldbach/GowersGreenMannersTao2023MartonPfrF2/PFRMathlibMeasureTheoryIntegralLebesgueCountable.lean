import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/Mathlib/MeasureTheory/Integral/Lebesgue/Countable.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

open ENNReal

namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
variable [MeasurableSingletonClass α]

lemma lintegral_eq_sum (μ : Measure α) (f : α → ℝ≥0∞) [Fintype α] :
    ∫⁻ x, f x ∂μ = ∑ x, μ {x} * f x := by
  simp_rw [lintegral_fintype, mul_comm]

lemma lintegral_eq_tsum (μ : Measure α) (f : α → ℝ≥0∞) [Countable α] :
    ∫⁻ x, f x ∂μ = ∑' x, μ {x} * f x := by
  simp_rw [lintegral_countable', mul_comm]

lemma setLIntegral_eq_sum (μ : Measure α) (s : Finset α) (f : α → ℝ≥0∞) :
    ∫⁻ x in s, f x ∂μ = ∑ x ∈ s, μ {x} * f x := by
  simp_rw [mul_comm, lintegral_finset]

lemma lintegral_eq_single (μ : Measure α) (a : α) (f : α → ℝ≥0∞) (ha : ∀ b ≠ a, f b = 0) :
    ∫⁻ x, f x ∂μ = f a * μ {a} := by
  rw [← lintegral_add_compl f (.singleton _), lintegral_singleton,
    setLIntegral_congr_fun (.compl <| .singleton a), lintegral_zero, add_zero]
  simp +contextual [Set.EqOn, ha]

end MeasureTheory
