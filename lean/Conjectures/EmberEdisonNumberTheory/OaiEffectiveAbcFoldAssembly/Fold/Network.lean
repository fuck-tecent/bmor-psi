import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part029SlotDefs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/Network.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

noncomputable section

variable (p : Params)

 
set_option maxRecDepth 8192 in
structure Network (P : PacketSys (G p.s ℤ)) (y : p.Label → Fin p.σ.n → ℤ) where
  start : ℝ
  hub : ℝ
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  size : log (Fintype.card D) ≤ p.H ^ 3
  size_minus : log (Fintype.card (Box p.s start)) ≤ p.σ.B
  size_plus : log (Fintype.card (Box p.s hub)) ≤ p.σ.cmask * p.σ.B
  minus : D → Box p.s start
  plus : D → Box p.s hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : p.Label → Fin p.σ.n → Matrix D D ℤ
  via_good (i : p.Label) :
    Good P (fun x => (minus x).val) (fun x => (plus x).val)
      via (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.lam * p.σ.B))
  leg_good (i j) :
    Good P (fun x => (plus x).val) (fun x => (plus x).val * central p.s (y i j))
      (leg i j) (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.kappa * p.σ.B))
  leg_cong (ℓ : p.primes) (j) : red ℓ (leg (some ℓ) j) = red ℓ (leg none j)

variable {p} {P : PacketSys (G p.s ℤ)} {y : p.Label → Fin p.σ.n → ℤ}

instance (N : Network p P y) : Fintype N.D := N.fin
instance (N : Network p P y) : DecidableEq N.D := N.dec
instance (N : Network p P y) : Nonempty N.D := N.nonempty

end

 
set_option maxRecDepth 8192 in
def SimultaneousTransport : Prop :=
  ∀ (p : Params) (P : PacketSys (G p.s ℤ)) (y : p.Label → Fin p.σ.n → ℤ),
    P.Strong p.σ.a p.q →
    (∀ j, |(y none j : ℝ)| ≤ exp (3 * p.H / p.k)) →
    (∀ ℓ j, |(y (some ℓ) j : ℝ)| ≤ exp (p.X ^ 6)) →
    (∀ (ℓ : p.primes) j, (ℓ.val : ℤ) ^ p.s ∣ y none j - y (some ℓ) j) →
    Nonempty (Network p P y)

end OAI.NumberTheory.ABC.Effective.Fold
