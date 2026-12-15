import Mathlib
import Conjectures.Goldbach.BealFourBox.W000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.WindowPrice.Transfer
section
namespace OAI.NumberTheory.Beal.WindowPrice.TestPrice
variable {K : Type} [Field K] {b : TestPrice K}
variable {ι : Sort*} {c : ι → TestPrice K}
theorem transferLE (ht : Transfer b c) (f g : TestPrice K → ℝ)
    (hf : Aff f) (hg : Aff g) :
    (∀ i, f (c i) ≤ g (c i)) → f b ≤ g b := ht.le hf hg
theorem transferEq (ht : Transfer b c) (f g : TestPrice K → ℝ)
    (hf : Aff f) (hg : Aff g) :
    (∀ i, f (c i) = g (c i)) → f b = g b := ht.eq hf hg
end OAI.NumberTheory.Beal.WindowPrice.TestPrice
end
