import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part113FiniteObstruction

/-
Adapted from OpenAI/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Upstream source: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Cost/Main.lean
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
Goldbach adaptation: expose the indicated result through a research desk entry point.
-/

theorem Conjectures.JoshiAbc.OpenaiTensorCost :
    OAI.NumberTheory.ABC.Cost.PriceJump ∧
    OAI.NumberTheory.ABC.Cost.NoTransport := by
  exact ⟨OAI.NumberTheory.ABC.Cost.price_jump, OAI.NumberTheory.ABC.Cost.no_transport⟩
