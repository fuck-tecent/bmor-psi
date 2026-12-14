import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.LatticeCounts
import Conjectures.EmberEdisonNumberTheory.OaiPattersonEisensteinAdditiveLargeSieve.Estimates_HuxleyProof

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPattersonEisensteinAdditiveLargeSieve :
    (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ Q Z : ℝ, 1 ≤ Q → 1 ≤ Z →
    ∀ v : OAI.CubicFirstMoment.Eisenstein → ℂ,
      (∑ q ∈ OAI.CubicFirstMoment.nonzeroNormBall Q, ∑' h : OAI.CubicFirstMoment.Residues q, if IsUnit h then
        ‖∑ n ∈ OAI.CubicFirstMoment.nonzeroNormBall Z,
          v n * (let z : ℂ := (n : ℂ) * (OAI.CubicFirstMoment.residueRepresentative q h : ℂ) /
                              ((1 + 2 * OAI.CubicFirstMoment.omega) * (q : ℂ))
                 Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + star z)))‖ ^ 2
        else 0) ≤ C * (Q ^ 2 + Z) * ∑ n ∈ OAI.CubicFirstMoment.nonzeroNormBall Z, ‖v n‖ ^ 2) := by
  classical
  obtain ⟨C, hC, hbound⟩ := OAI.CubicFirstMoment.huxleyAdditiveLargeSieve_proved
  refine ⟨C, hC, fun Q Z hQ hZ v => ?_⟩
  calc
    _ = OAI.CubicFirstMoment.huxleySieveMass Q Z v := by
      unfold OAI.CubicFirstMoment.huxleySieveMass
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold OAI.CubicFirstMoment.huxleyModulusMass
      refine tsum_congr fun h => ?_
      by_cases hu : IsUnit h <;>
        simp only [hu, if_pos, if_neg, OAI.CubicFirstMoment.additiveSievePolynomial,
          OAI.CubicFirstMoment.huxleyPhase, OAI.CubicFirstMoment.traceLambda]
    _ ≤ _ := hbound Q Z hQ hZ v
