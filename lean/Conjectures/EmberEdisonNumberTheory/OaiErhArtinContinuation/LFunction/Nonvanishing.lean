import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.Complex
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/Nonvanishing.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Arith NumberField

 
def ArtinNonvanishing : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (ρ : Artin qbar (GK K))
    (S : Finset (FinPlace K)) (s : ℂ),
    0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → ρ.complexL S s ≠ 0

end OAI.NumberTheory.ExtendedRiemannHypothesis
