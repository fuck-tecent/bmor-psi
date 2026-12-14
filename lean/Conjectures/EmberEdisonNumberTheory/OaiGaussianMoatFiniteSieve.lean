import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiGaussianMoatLattice
import Conjectures.EmberEdisonNumberTheory.OaiGaussianMoatFiniteSieve.GaussianMoat.Main

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the OpenAI math release and its contributors.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/GaussianMoat/Main.lean
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.OaiGaussianMoatFiniteSieve :
    (OAI.GaussianMoat.FiniteSieveEndpoint ∧
    OAI.GaussianMoat.MainEndpoint ∧ OAI.GaussianMoat.UniformEndpoint) := by
  exact ⟨OAI.GaussianMoat.finiteSieveEndpoint_proved, OAI.GaussianMoat.fullMain⟩
