import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part100Reduction

/-
Adapted from OpenAI/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Upstream source: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Assembly/Reduction.lean
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
Goldbach adaptation: expose the indicated result through a research desk entry point.
-/

theorem Conjectures.JoshiAbc.OpenaiAssemblyObstruction :
    OAI.NumberTheory.ABC.Cost.NoTransport → OAI.NumberTheory.ABC.FiniteObstruction := by
  exact OAI.NumberTheory.ABC.Assembly.reduction
