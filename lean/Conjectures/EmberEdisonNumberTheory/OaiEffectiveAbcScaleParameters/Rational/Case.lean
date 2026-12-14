import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part090Split
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Bounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Rational/Case.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC.Rational

 
structure Case extends Params where
  ε : ℝ
  t : Triple
  εpos : 0 < ε
  εle : ε ≤ 1 / 100
  init : 40 ≤ ε * Real.log s
  H_target : H = t.H
  deficit : t.R ≤ (1 - 100 * ε) * t.H

namespace Case
variable (C : Case)

def param : Param where
  eps := C.ε
  s := C.s
  k := C.k
  epos := C.εpos
  ele := C.εle
  sbig := C.init
  klim := by exact (pow_le_pow_right₀ C.one_le_s (by decide : 10 ≤ 300)).trans C.s_pow

lemma bad : C.param.Bad C.t := by
  refine ⟨?_, C.deficit⟩
  rw [← C.H_target]
  refine le_trans ?_ (C.k_pow_le.trans C.X_le_H)
  exact pow_le_pow_right₀ C.one_le_k (by decide)

end Case
end OAI.NumberTheory.ABC.Effective.Rational
