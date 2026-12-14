import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Controlled
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part063RestoreDecoder

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Price/Obstruction.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC

 
def Obstruction : Prop :=
  ∀ (p : Params) {K : Type} [Field K] [NumberField K] (d : Cost.Data K p.σ p.Label),
    Controlled p d.toLooseProbeData →
    Real.log (Fintype.card d.D) ≤ p.H ^ 3 →
    (∀ ℓ : p.primes, ∀ j, Transport.red ℓ (d.R (some ℓ) j) = Transport.red ℓ (d.R none j)) →
    (∀ f : Fin p.σ.N → p.Label, (d.restrict f).Decodable) →
    False

end OAI.NumberTheory.ABC.Effective.Price
