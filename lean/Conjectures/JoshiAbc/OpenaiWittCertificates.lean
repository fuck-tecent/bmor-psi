import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part104Reduction
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part090Split

/-
Adapted from OpenAI/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Upstream source: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Rational/Residual.lean
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
Goldbach adaptation: expose the indicated result through a research desk entry point.
-/

theorem Conjectures.JoshiAbc.OpenaiWittCertificates :
    OAI.NumberTheory.ABC.Vanishing.StabilityLemma →
      OAI.NumberTheory.ABC.Rational.ResidualLemma ∧ OAI.NumberTheory.ABC.Rational.SplitLemma := by
  intro stability
  exact ⟨OAI.NumberTheory.ABC.Rational.residual_of_stability stability, OAI.NumberTheory.ABC.Rational.splitLemma⟩
