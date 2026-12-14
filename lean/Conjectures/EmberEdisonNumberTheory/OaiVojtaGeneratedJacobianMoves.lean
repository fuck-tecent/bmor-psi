import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_AlgebraicIndependence
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_Interpolation

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves :
    (∀ {I K : Type} [Field K] [CharZero K] [DecidableEq I]
      (x : I → K) (i : I) (p : Polynomial K), AlgebraicIndependent ℚ x →
      p.Monic → 2 ≤ p.natDegree → (∀ n, p.coeff n ∈ Algebra.adjoin ℚ (x '' {j | j ≠ i})) →
      AlgebraicIndependent ℚ (Function.update x i (p.eval (x i))) ∧ p.derivative.eval (x i) ≠ 0) := by
  intro I K _ _ _ x i p hx hp hdeg hcoeff
  have move := OAI.NumberTheory.Vojta.Unbounded.Switch.Move.monic (x := x) i p hp hdeg hcoeff
  exact ⟨OAI.NumberTheory.Vojta.Unbounded.Switch.Move.ai move hx, OAI.NumberTheory.Vojta.Unbounded.Switch.Move.ne_zero move hx⟩
