import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiErhEulerUniqueness.EulerUniqueness

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/Uniqueness.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiErhEulerUniqueness : (by
  classical
  exact
    ∀ {ι : Type*} (D : ι → ℂ → ℂ) (S : Finset ι) (L L' : ℂ → ℂ),
      MeromorphicNFOn L Set.univ → MeromorphicNFOn L' Set.univ →
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => if v ∈ S then 1 else (D v s)⁻¹) (L s)) →
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => if v ∈ S then 1 else (D v s)⁻¹) (L' s)) →
      L = L') := by
  classical
  intro ι D S L L' hL hL' h h'
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.meromorphic_euler_unique D S L L' hL hL' h h'
