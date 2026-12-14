import Mathlib.Data.ZMod.Basic

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/Mathlib/Data/ZMod/Basic.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

namespace Set

lemma sub_eq_add (A : Set G) : A - A = A + A := by
  simp [← Set.image2_add, ← Set.image2_sub, ZModModule.sub_eq_add]

end Set
