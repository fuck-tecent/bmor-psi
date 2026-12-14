import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Controlled
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Criterion.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective

open ABC NumberField Filter
open Real (exp)

 
set_option maxRecDepth 8192 in
structure Example (P : Params) (K : Type) [Field K] [NumberField K]
    extends LooseProbeData K P.σ P.Label where
  controlled : Controlled P toLooseProbeData
   
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  axis_bound : Fintype.card Axis ≤ P.Q
  z : P.Label → Axis → ℤ
  z_none (x) : |(z none x : ℝ)| ≤ exp (2 * P.H / P.k)
  z_some (ℓ x) : |(z (some ℓ) x : ℝ)| ≤ exp (P.X ^ 5)
  z_congr (ℓ : P.primes) (x : Axis) : (ℓ.val : ℤ) ^ P.s ∣ z none x - z (some ℓ) x
  cert : ∃ᶠ p : ℕ in atTop,
    ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
    ∀ target, HasCert (fun i x => (z i x : Witt.W p P.s (ZMod p)))
      (fun i l => (probe i l).map red) first target
      (P.σ.Cstar * P.T * (p : ℝ) ^ (P.s - 1))
      (P.σ.rho * P.T * (p : ℝ) ^ (P.s - 1))


instance {P : Params} {K : Type} [Field K] [NumberField K] (E : Example P K) :
    Fintype E.Axis := E.axisFin

instance {P : Params} {K : Type} [Field K] [NumberField K] (E : Example P K) :
    DecidableEq E.Axis := E.axisDec

instance {P : Params} {K : Type} [Field K] [NumberField K] (E : Example P K) :
    Nonempty E.Axis := E.axisNe

 
def Criterion : Prop :=
  ∀ (P : Params) (K : Type) [Field K] [NumberField K] (_ : Example P K), False

end OAI.NumberTheory.ABC.Effective
