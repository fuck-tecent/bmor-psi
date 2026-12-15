import Conjectures.Erdos.Oai14Beal.ProfilePart01

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/WindowPrice/Transfer.lean -/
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
