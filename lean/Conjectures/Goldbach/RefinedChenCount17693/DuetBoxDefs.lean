import Conjectures.Goldbach.RefinedChenCount17693.DuetBox
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBoxDefs

/-!
SPDX-License-Identifier: Apache-2.0

The same single-exponent factorization as in the three-prime argument
suffices for the two-prime tail. The factorization follows qswsw's
WeakChenLi2026S1SieveLower/Distribution/Shape.lean in Goldbach-Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach/
-/
noncomputable section
namespace DuetBox
open Finset Filter Goldbach.Dyadic2k.HighModulus WangS1
open ChenBox (FixedSplit565)

def High (J A : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, ∀ w : ℕ → ℝ,
    FixedSplit565 J k B.ν w →
    |weightedError ((highModuliAbove565 (49999/100000) k).filter
      (fun r => Nat.Coprime L r)) w B.err| ≤
      ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^A

end DuetBox
end
