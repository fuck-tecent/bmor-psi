import Conjectures.JoshiAbc.OpenaiAssemblyObstruction
import Conjectures.JoshiAbc.OpenaiTensorCost

/-
Adapted from OpenAI/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Upstream source: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/FiniteObstruction.lean
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
Goldbach adaptation: expose the indicated result through a research desk entry point.
-/

theorem Conjectures.JoshiAbc.OpenaiFiniteObstruction :
    OAI.NumberTheory.ABC.FiniteObstruction := by
  exact Conjectures.JoshiAbc.OpenaiAssemblyObstruction Conjectures.JoshiAbc.OpenaiTensorCost.2
