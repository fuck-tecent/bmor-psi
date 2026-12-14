import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part043Slot
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldSmallMasks.Fold.SmallMasks

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/SmallMasks.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldSmallMasks : (by
  classical
  exact ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : p.primes) (x : OAI.NumberTheory.ABC.Decoder.G p.s ℤ),
    ∃ z : OAI.NumberTheory.ABC.Decoder.G p.s ℤ,
      OAI.LinearAlgebra.Unitriangular.map (Int.castRingHom (ZMod (ℓ.val ^ p.s))) z =
        OAI.LinearAlgebra.Unitriangular.map (Int.castRingHom (ZMod (ℓ.val ^ p.s))) x ∧
      ∀ i j, |(z i j : ℝ)| ≤ Real.exp (p.X ^ 2)) := by
  intro p ℓ x
  exact ⟨OAI.NumberTheory.ABC.Effective.Fold.reduce ℓ x, OAI.NumberTheory.ABC.Effective.Fold.reduceHom_reduce ℓ x,
    p.tiny_reduce ℓ x⟩
