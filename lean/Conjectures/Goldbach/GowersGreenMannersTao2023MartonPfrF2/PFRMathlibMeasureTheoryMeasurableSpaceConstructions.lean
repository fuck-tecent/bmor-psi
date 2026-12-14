import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

@[simp] theorem pfrMeasurableFst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (Prod.fst : α × β → α) := measurable_fst

@[simp] theorem pfrMeasurableSnd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (Prod.snd : α × β → β) := measurable_snd
