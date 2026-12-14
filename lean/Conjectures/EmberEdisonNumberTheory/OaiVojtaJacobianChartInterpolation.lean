import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_Interpolation
import Conjectures.EmberEdisonNumberTheory.OaiVojtaJacobianChartInterpolation.Unbounded_Switch_MonicInterpolation

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaJacobianChartInterpolation :
    ((∀ {I K : Type} [Field K] [CharZero K] [DecidableEq I] [Fintype I]
      {x y : I → K} {d : K}, AlgebraicIndependent ℚ x →
      OAI.NumberTheory.Vojta.Unbounded.Switch.Move x y d 1 → OAI.NumberTheory.Vojta.Unbounded.Switch.Interpolation x y d 1) ∧
    (∀ {I K : Type} [Field K] [CharZero K] [DecidableEq I] [Fintype I]
      {x : I → K} (i : I) (p : Polynomial K), p.Monic → 2 ≤ p.natDegree →
      (∀ n, p.coeff n ∈ OAI.NumberTheory.Vojta.Unbounded.Switch.others x i) →
      OAI.NumberTheory.Vojta.Unbounded.Switch.Interpolation x (Function.update x i (p.eval (x i)))
        (p.derivative.eval (x i)) p.natDegree)) := by
  exact ⟨fun hx h => OAI.NumberTheory.Vojta.Unbounded.Switch.interpolation_one hx h,
    fun i p hm hd hc => OAI.NumberTheory.Vojta.Unbounded.Switch.interpolation_monic i p hm hd hc⟩
