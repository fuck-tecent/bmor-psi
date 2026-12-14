import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithGalois
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithLocal
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithCFT

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/CFT/Odd.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith Local

namespace Arith.CFT.Char

variable {K : IntermediateField ℚ ℂ}

 
def IsOdd [NumberField K] [IsTotallyReal K] (χ : GalChar K) : Prop :=
  ∀ g, χ (archConjK K g) = -1

 
def Good (χ : GalChar K) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ g : GK K, cycQ p g = 1 ∧ χ g ≠ 1

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
