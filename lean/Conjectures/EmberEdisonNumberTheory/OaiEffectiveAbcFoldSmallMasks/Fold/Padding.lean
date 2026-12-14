import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldSmallMasks.Fold.IdentityTransport
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/Padding.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

 
def reduceHom (s ℓ : ℕ) : G s ℤ →* G s (ZMod (ℓ^s)) :=
  Unitriangular.map (Int.castRingHom _)

 
def reduce {s : ℕ} (ℓ : ℕ) (x : G s ℤ) : G s ℤ :=
  G.ofEntry fun r => Decoder.entry x r % (ℓ^s : ℕ)

 
def Tiny {s : ℕ} (W : ℝ) (x : G s ℤ) : Prop :=
  ∀ i j, |(x i j : ℝ)| ≤ exp W

 
set_option maxRecDepth 8192 in
structure Pad (p : Params) (P : PacketSys (G p.s ℤ)) (L : ℝ) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  box : I → Box p.s L
  even : EvenFibers box
  log_card : log (Fintype.card I) ≤ p.X ^ 200
  match_small {x : G p.s ℤ} : Tiny (p.X ^ 10) x →
    Match (fun i => (box i).val) (fun i => (box i).val * x) (1 / p.X ^ 50)
  repair (ℓ : p.primes) {x y : G p.s ℤ} :
    Tiny (p.X ^ 10) x → Tiny (p.X ^ 10) y → reduceHom p.s ℓ x = reduceHom p.s ℓ y →
    IdTrip P ℓ (fun i => (box i).val * x) (fun i => (box i).val * y)
      (p.q * p.X ^ 200) (1 / p.X ^ 50)

instance {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ} (b : Pad p P L) : Fintype b.I := b.finite
instance {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ} (b : Pad p P L) : Nonempty b.I := b.nonempty

 
abbrev Pad.mask {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ} (b : Pad p P L)
    (i : b.I) : G p.s ℤ :=
  (b.box i).val

end OAI.NumberTheory.ABC.Effective.Fold
