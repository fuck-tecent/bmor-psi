import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

open Set

namespace MeasureTheory
variable {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}

@[simp] theorem pfrAEMeasurableOfMeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} (h : Measurable f) : AEMeasurable f μ := h.aemeasurable

lemma measure_eq_univ_of_forall_singleton (hμ : ∀ x ∈ sᶜ, μ {x} = 0) : μ s = μ .univ := by
  apply le_antisymm (measure_mono (subset_univ _))
  rw [← Set.union_compl_self s]
  apply (measure_union_le _ _).trans
  have : μ sᶜ = 0 := (measure_null_iff_singleton (Set.to_countable _)).2 fun i ↦ hμ _
  simp [this]

end MeasureTheory
