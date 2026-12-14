import Conjectures.EmberEdisonNumberTheory.OaiOstmannFiniteSummands.Ostmann.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannFiniteSummands.Ostmann.FiniteFactor

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/FiniteSummands.lean
Apache License 2.0.
-/

namespace OAI



namespace Ostmann



theorem not_eventuallyPrimeSumset_of_finite_left {A B : Set ℕ}
    (hA : A.Nontrivial) (hfin : A.Finite) : ¬ EventuallyPrimeSumset A B := by
  intro h
  exact finite_factor_impossible A B hfin hA h


theorem not_eventuallyPrimeSumset_of_finite_right {A B : Set ℕ}
    (hB : B.Nontrivial) (hfin : B.Finite) : ¬ EventuallyPrimeSumset A B := by
  intro h
  exact not_eventuallyPrimeSumset_of_finite_left hB hfin h.symm


theorem infinite_summands {A B : Set ℕ} (hA : A.Nontrivial) (hB : B.Nontrivial)
    (h : EventuallyPrimeSumset A B) : A.Infinite ∧ B.Infinite := by
  constructor
  · exact fun hfin => not_eventuallyPrimeSumset_of_finite_left hA hfin h
  · exact fun hfin => not_eventuallyPrimeSumset_of_finite_right hB hfin h

end Ostmann

end OAI
