import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part104Reduction

/-
Adapted from OpenAI/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Upstream source: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Rational/Reduction.lean
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
Goldbach adaptation: expose the indicated result through a research desk entry point.
-/

theorem Conjectures.JoshiAbc.OpenaiRationalReduction :
    OAI.NumberTheory.ABC.FiniteObstruction →
      OAI.NumberTheory.ABC.Vanishing.TargetLemma →
      OAI.NumberTheory.ABC.Rational.ProbeLemma →
      OAI.NumberTheory.ABC.Rational.ResidualLemma →
      OAI.NumberTheory.ABC.Rational.SplitLemma →
      OAI.NumberTheory.ABC.Conjecture := by
  intro obstruction target probes residual split
  exact OAI.NumberTheory.ABC.Rational.of_forbidden
    (OAI.NumberTheory.ABC.Rational.assemble
      (OAI.NumberTheory.ABC.Rational.integerObstruction_of_finiteObstruction obstruction)
      target probes residual split)
