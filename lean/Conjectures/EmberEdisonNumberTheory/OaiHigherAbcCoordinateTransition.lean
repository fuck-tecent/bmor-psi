import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcCoordinateTransition.Unbounded_HigherAbc_CoordinateIndices

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiHigherAbcCoordinateTransition :
    (∀ (n : ℕ) (k : Fin (n + 1)), ∃ M : (Matrix (Fin n) (Fin n) ℤ)ˣ,
      ∀ (R : Type) [CommRing R] (a : Fin (n + 1) → R), Finset.univ.sum a = 0 →
        Matrix.mulVec (M.val.map (Int.castRingHom R))
          (a ∘ (fun i : Fin n => Equiv.swap k (Fin.last n) i.castSucc)) = a ∘ Fin.castSucc) := by
  intro n k
  exact OAI.NumberTheory.Vojta.Unbounded.HigherAbc.transition k
