import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartCommonGenerators.Vojta_Geometry_WittTransition_JacobianPolynomial
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittLengthThreshold.Jacobian_WittLengthThreshold
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartPolynomial.Jacobian_ChartCertificate

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartPolynomial :
    (∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
      (n : ℝ) (m : ℕ) (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
      10 ≤ n → (Fintype.card I : ℝ) ≤ n → (Fintype.card A : ℝ) ≤ n →
      (Z.totalDegree : ℝ) ≤ n → (∀ a i, ((N a i).totalDegree : ℝ) ≤ n) →
      Z ≠ 0 → (∀ a, OAI.NumberTheory.Vojta.Geometry.Jacobian.clearedJacobian Z (N a) ≠ 0) →
      (Real.exp^[6] n) ≤ (m : ℝ) →
      Filter.Eventually (fun p : ℕ => ∀ [Fact p.Prime],
        OAI.NumberTheory.Vojta.Geometry.Jacobian.HasChartPoly Z N (1 / n ^ 6) m (m ^ 3 * p ^ m) p) Filter.atTop) := by
  intro I A _ _ _ n m Z N hn hi ha dz dn hz hj hm
  exact OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.exists_chart_polynomial hn hi ha dz dn hz hj hm
