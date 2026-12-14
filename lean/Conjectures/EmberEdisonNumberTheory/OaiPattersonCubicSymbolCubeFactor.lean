import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSquarefreeNorm.SquarefreeGauss
import Conjectures.EmberEdisonNumberTheory.OaiPattersonCubicSymbolCubeFactor.Estimates_StructuredResidualFrequencies

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPattersonCubicSymbolCubeFactor :
    (∀ (S : Finset OAI.CubicFirstMoment.Eisenstein), (∀ z ∈ S, OAI.CubicFirstMoment.primary z) →
      ∀ (v e j : OAI.CubicFirstMoment.Eisenstein) (w : OAI.CubicFirstMoment.Eisenstein → ℂ),
      ((@Finset.filter _ (fun z => IsCoprime z e) (Classical.decPred _) S).sum
        (fun z => w z * OAI.CubicFirstMoment.cubicSymbol z (v * j^3))) =
      (@Finset.filter _ (fun z => IsCoprime z (e * j)) (Classical.decPred _) S).sum
        (fun z => w z * OAI.CubicFirstMoment.cubicSymbol z v)) := by
  exact OAI.CubicFirstMoment.cubicSymbol_sum_cube_factor
