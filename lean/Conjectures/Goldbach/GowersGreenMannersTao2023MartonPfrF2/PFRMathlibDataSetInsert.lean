import Mathlib.Data.Set.Insert

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/Mathlib/Data/Set/Insert.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

namespace Set
variable {α : Type*} {s t : Set α}

@[simp] alias ⟨_, inter_singleton_eq_empty'⟩ := inter_singleton_eq_empty

@[simp] alias ⟨_, singleton_inter_eq_empty'⟩ := singleton_inter_eq_empty

end Set
