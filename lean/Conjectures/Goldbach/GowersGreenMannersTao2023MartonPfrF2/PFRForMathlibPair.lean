import Mathlib.Util.Notation3
import Mathlib.Tactic.Basic

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/ForMathlib/Pair.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

abbrev pfrRandomPair {Ω S T : Type*} (X : Ω → S) (Y : Ω → T) (ω : Ω) : S × T := (X ω, Y ω)

@[simp]
lemma pfrRandomPair_eq {Ω S T : Type*} {X : Ω → S} {Y : Ω → T} {ω : Ω} :
    ((pfrRandomPair X Y) : Ω → S × T) ω = (X ω, Y ω) := rfl
