import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBox
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Shape

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from modules below under
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach

Goldbach-Proofs, Apache-2.0,
WeakChenLi2026S1SieveLower/Distribution/Shape.lean, WangS1.RawSplit565,
adapted to use the single short-side exponent of a given prime box.
-/
noncomputable section
namespace ChenBox
open Finset Filter Goldbach.Dyadic2k.HighModulus WangS1

def FixedSplit565 (J k : ℕ) (ν : ℝ) (c : ℕ → ℝ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
    (∑ i, |b i|) ≤ (1 + (k : ℝ))^J ∧
    (∀ i, APFactor565 J k ν (α i) (β i) ∧ Shape565 (2^k) J ν (β i)) ∧
    ∀ r ∈ highModuli565 k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

def High (J A : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, ∀ w : ℕ → ℝ,
    FixedSplit565 J k B.ν w →
    |weightedError ((highModuliAbove565 (49999/100000) k).filter
      (fun r => Nat.Coprime L r)) w B.err| ≤
      ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^A

end ChenBox
end
