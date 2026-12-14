import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part075Target
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part040Main
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part059Main

/-
Adapted from OpenAI/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Upstream source: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Vanishing/Target.lean
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
Goldbach adaptation: expose the indicated result through a research desk entry point.
-/

theorem Conjectures.JoshiAbc.OpenaiWittVanishing :
    OAI.NumberTheory.ABC.Vanishing.TargetLemma ∧
    OAI.NumberTheory.ABC.Vanishing.StabilityLemma := by
  exact ⟨OAI.NumberTheory.ABC.Vanishing.target_of_aux_bad OAI.NumberTheory.ABC.Count.auxBound OAI.NumberTheory.ABC.Zero.badBound,
    OAI.NumberTheory.ABC.Vanishing.stability⟩
