import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part115PolynomialApproximation

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation
section

/-! # Polynomial approximation and the curve-period subspace theorem -/

section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

theorem Approx.pi_polynomial_approximation : Approx.Headline Real.pi :=
  Approx.PiHeadline.assembled

theorem real_curve_period_approximation : Approx.PeriodRealLaw :=
  OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRealLaw.assembled

theorem curve_period_subspace_theorem : ProjectiveTheorem :=
  OAI.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem.assembled

theorem curve_period_subspace_theorem_int : IntegerTheorem :=
  OAI.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem.assembled

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
