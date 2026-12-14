import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Controlled
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part063RestoreDecoder
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcPriceObstruction.Price.RepeatedTarget

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Price/RepeatedTarget.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcPriceObstruction : (by
  classical
  exact ∀ (p : OAI.NumberTheory.ABC.Effective.Params) {K : Type} [Field K] [NumberField K]
    (d : OAI.NumberTheory.ABC.Cost.Data K p.σ p.Label),
    OAI.NumberTheory.ABC.Effective.Controlled p d.toLooseProbeData →
    Real.log (Fintype.card d.D) ≤ p.H ^ 3 →
    (∀ ℓ : p.primes, ∀ j, OAI.NumberTheory.ABC.Transport.red ℓ (d.R (some ℓ) j) =
      OAI.NumberTheory.ABC.Transport.red ℓ (d.R none j)) →
    (∀ f : Fin p.σ.N → p.Label, (d.restrict f).Decodable) → False) := by
  exact OAI.NumberTheory.ABC.Effective.Price.obstruction
