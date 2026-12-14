import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramJacobiPrime.Jacobi

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicGramJacobiPrime :
    (∀ {p : OAI.CubicFirstMoment.Eisenstein}, OAI.CubicFirstMoment.primaryPrime p →
      OAI.CubicFirstMoment.gaussAtPrime p ^ 3 = -(p : ℂ) / (Real.sqrt (OAI.CubicFirstMoment.norm p) : ℂ)) := by
  intro p hp
  exact OAI.CubicFirstMoment.gaussAtPrime_cube hp
