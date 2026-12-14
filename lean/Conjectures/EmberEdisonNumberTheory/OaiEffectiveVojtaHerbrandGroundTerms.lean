import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandGroundTerms.HerbrandSearch_Soundness

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandGroundTerms :
    (Function.Injective (fun p : List ℕ × List ℕ =>
      Nat.pair (p.1.foldr (fun i j => Nat.pair i j + 1) 0)
        (p.2.foldr (fun i j => Nat.pair i j + 1) 0) + 1)) := by
  exact OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.term_inj
